import Rule30.WatchExcursion

/-!
Effective finite-patch formats for arbitrary starting depths and
payloads, including the 256 policies on two literal sites.
-/
namespace Rule30.Watched.Control.Edge

def code (x : Code Nat) : Encoding where
  left := Watched.code.left
  right := Watched.code.right
  start _ := 1
  data w := List.ofFn fun i : Fin ((x w).log2+1) => (x w).testBit i.val

theorem encoded (x : Code Nat) (w : List Bool) :
    (code x).row w=state 0 (x w) := by
  funext i
  by_cases l : i<1
  · have u := congrFun (Watched.encoded []) i
    rw [Encoding.row,if_pos (show i<Watched.code.start [] from l),row,Watched.left _ _ (by omega)] at u
    rw [Encoding.row,if_pos (show i<(code x).start w from l),Watched.left _ _ (by omega)]
    exact u
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<(code x).start w by change ¬1+↑j<(1:Int);omega),Watched.right]
  simp only [code,List.length_ofFn,show (1+↑j-(1:Int)).toNat=j by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i e
  rw [short _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem encoded_correct (p : Code Machine) (w : List Bool) :
    alarm.eventually ((code (fun y => raw (p y))).row w) ↔ Halts advance stop (p w) := by
  rw [encoded]
  exact correct _

namespace Policy

open Gates (Op result)

def bits (g h : Op) (a b : Bool) (extra : Nat) :=
  load g h a b + 2^140*extra

private theorem fits : ∀ g h : Op, ∀ a b : Bool, load g h a b<2^31 := by decide +kernel

theorem encode (g h : Op) (a b : Bool) (extra : Nat) :
    present (bits g h a b extra) g h a b := by
  have t := fits g h a b
  unfold present bits
  omega

theorem chosen (g h : Op) (a b : Bool) (extra d : Nat) :
    alarm.eventually (seed (d,bits g h a b extra)) ↔ d=0 ∧ result g a b=true :=
  decision (encode _ _ _ _ _) _

theorem left_code (x n : Code Nat) (ops : Code (List Store.Instruction)) (w : List Bool) :
    let cs := fun v => hold 30 (hold (2*n v) (release++Store.train (ops v) finalTest))
    (encoding cs (fun v => block (x v))).row w = runProgram (x w) (n w) (ops w) := by
  apply Control.encoded
  rw [duration]
  omega

end Policy
end Rule30.Watched.Control.Edge
