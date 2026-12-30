import Trees
import Prefix
namespace P306
open P306.Tree
structure Move (b : Bool) where
  dir : Bool
  side : Tree
  next : Bool
  ok : side.legal
  rule : if dir then next ≠ b else side.accepts b

namespace Move
variable {b : Bool}

def frame (m : Move b) : Frame := ⟨b, m.dir, m.side⟩

def win (d : Bool) (m : Move b) : Prop := m.dir ≠ d ∧ neg m.side
end Move
end P306
