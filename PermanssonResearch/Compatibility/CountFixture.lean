import Init

/-! Exact ordered atom lists compiled from the same source bytes in both Lean environments. -/
namespace PermanssonResearch.Compatibility.CountFixture

def inputs : List (Bool × Nat) := [(false,1), (false,2), (true,3), (true,0)]
def comparison : List (Bool × Nat) := [(false,1), (true,3)]

def firstRows : Bool → List (Bool × Nat)
  | false => [(false,1), (true,1)]
  | true => comparison

def secondRows : Bool → List (Bool × Nat)
  | false => [(false,2), (true,1)]
  | true => [(false,1), (true,2)]

end PermanssonResearch.Compatibility.CountFixture
