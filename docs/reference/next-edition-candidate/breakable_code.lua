-- Preserve every literal code character while permitting line breaks in long
-- source paths and digests.  Braced character primitives protect TeX special
-- characters from seqsplit's scanner.  The bookmark branch keeps plain text.
local function breakable(element, command)
  local characters = {}
  for _, codepoint in utf8.codes(element.text) do
    characters[#characters + 1] = '{\\char' .. codepoint .. '}'
  end
  local plain = pandoc.write(pandoc.Pandoc({pandoc.Para({pandoc.Str(element.text)})}), 'latex')
  plain = plain:gsub('%s+$', '')
  return pandoc.RawInline('latex', '\\texorpdfstring{\\' .. command .. '{' ..
    table.concat(characters) .. '}}{' .. plain .. '}')
end

function Code(element)
  if not FORMAT:match('latex') then return nil end
  return breakable(element, 'BreakableCode')
end

function Str(element)
  if not FORMAT:match('latex') then return nil end
  if #element.text >= 16 and (element.text:find('/', 1, true) or
      element.text:find('_', 1, true)) then
    return breakable(element, 'BreakableText')
  end
end

-- Pandoc derives PDF outline text from the original Markdown heading inlines.
-- A raw-inline replacement there would drop code or a slash-delimited phrase
-- from the outer bookmark string. Preserve headings and transform body text.
return {{
  traverse = 'topdown',
  Header = function(header) return header, false end,
  Code = Code,
  Str = Str
}}
