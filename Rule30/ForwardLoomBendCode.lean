import Rule30.ForwardLoomBendControls

/-! Finite installation with a common 85-site western period and
26-site eastern period. The launch switch is a single cell. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile

def edge (n : Nat) := inlet n-7
def width (n : Nat) := 78*(n+2)+33
def word (n : Nat) (b : Bool) := b::List.replicate n false
def patch (n : Nat) (b : Bool) :=
  List.ofFn fun i : Fin (width n) => input n b (edge n+↑i.val)
def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 85 => wall.testBit (84-i.val),by simp⟩
  right := ⟨List.ofFn fun i : Fin 26 => (tile false).testBit i.val,by simp⟩
  start := fun w => edge w.tail.length
  data := fun w => patch w.tail.length (w.head?.getD false)

variable (n : Nat) (b : Bool)

theorem outside (i : Int) (h : i≠sender n+11) : input n b i=idle n i := by
  cases b
  · rfl
  exact (Classical.byContradiction fun g => h ((single n i).mp g)).symm

set_option maxRecDepth 5000 in
theorem encoded : code.row (word n b)=input n b := by
  funext i
  rw [Encoding.row]
  simp only [code,word,List.tail_cons,List.head?_cons,Option.getD_some,List.length_replicate]
  split
  · rename_i h
    rw [outside _ _ _ (by unfold edge inlet Phase.lip at h;omega),
      idle,ground,if_pos (by unfold edge at h;omega),west]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    congr 1;unfold edge at *;omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,List.length_replicate]
    rw [show edge n+↑(i-edge n).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  have u : sender n+26≤i := by unfold width edge inlet Phase.lip at h;omega
  rw [outside _ _ _ (by omega),shifted n _ (by unfold inlet Phase.lip;omega)]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch,lane]
  change (tile false).testBit _=(tile false).testBit _
  congr 1;unfold edge width inlet Phase.lip;omega

theorem report (t : Nat) :
    let x := code.row (word n b)
    (Alarm (run x t) ∧ ∀ u<t, ¬Alarm (run x u)) ↔ b=true ∧ t=68*(n+2)+29 := by
  dsimp only
  rw [encoded,first,deadline,date,Phase.transit]

theorem stages :
    let x := code.row (word n b)
    let t := 68*(n+2)+9
    Round (run x t) 0 (!b) ∧ Round (run x (t+10)) (-4) b := by
  dsimp only
  rw [encoded,run_add _ (68*(n+2)+9) 10]
  have h := (arrive n b).natural
  exact ⟨h.1,by simpa only [Bool.not_not] using h.2.2⟩

end Rule30.ForwardLoom.Bend
