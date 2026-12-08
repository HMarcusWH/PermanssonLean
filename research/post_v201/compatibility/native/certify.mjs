// The native CLI searches. Its separate exported constructor accepts a supplied witness.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [runtime, input] = process.argv.slice(2);
const { certifyLinearProgram } = await import(pathToFileURL(runtime + "/planner.mjs"));
const { encodeProof } = await import(pathToFileURL(runtime + "/verify.mjs"));
const { problem, witness } = JSON.parse(readFileSync(input, "utf8"));
process.stdout.write(encodeProof(certifyLinearProgram(problem, witness)));
