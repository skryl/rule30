import Rule30.QuickStopTripwireWindowReplay

/-! Any two successive writes of 11 expose the same intervention
window on the first. The changed cell or cells are outside both
the queue and its selector. The resulting suffix uses ordinary steps. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

variable {x : Row} {j : Nat}

theorem prepared (a : Board x) (h : ∀i<j+2,stop x i=false) :
    Shows (run x (22*j)) normal := by
  have e (i : Nat) : row x (2*i)=run x (22*i) := by
    rw [row,show 11*(2*i)=22*i by omega]
  have u (i : Nat) (l : i<j+2) :
      Displays (run x (22*i)) .one ∧ select (pins (run x (22*i)))=.eleven := by
    rw [←e]
    have s := h i l
    simp only [stop,decide_eq_false_iff_not,Decidable.not_not] at s
    exact ⟨((a.waiting h).2 _ l).1,s⟩
  have s := u j (by omega)
  have r := u (j+1) (by omega)
  apply repeated s.1 s.2
  rw [←run_add,show 22*j+22=22*(j+1) by omega,target,r.1.2]
  exact r.2

def inject (m : Fin 6) (x : Row) : Row := fun i =>
  if 26≤i ∧ i≤30 then x i ^^ (mask m).testBit (i-26).toNat else x i

theorem swap (x : Row) (i : Int) :
    inject 0 x i=if i=26 ∨ i=27 then !x i else x i := by
  rw [inject]
  by_cases h : 26≤i ∧ i≤30
  · rw [if_pos h]
    rcases (show i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> simp [mask] <;>
        first | exact Bool.xor_true _ | exact Bool.xor_false _
  rw [if_neg h,if_neg (by omega)]

theorem single (x : Row) (i : Int) :
    inject 2 x i=if i=29 then !x i else x i := by
  rw [inject]
  by_cases h : 26≤i ∧ i≤30
  · rw [if_pos h]
    rcases (show i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> simp [mask] <;>
        first | exact Bool.xor_true _ | exact Bool.xor_false _
  rw [if_neg h,if_neg (by omega)]

theorem injects (h : Shows x normal) (m : Fin 6) : Shows (inject m x) (packet m) := by
  refine ⟨fun i => by rw [inject,if_neg (by omega),h.1],?_⟩
  have l : ∀v : Fin 6,packet v<2^31 := by decide +kernel
  rw [←Nat.mod_eq_of_lt (l m)]
  apply Twenty.equal_mod
  intro i v
  rw [location _ (by omega),pins,inject,packet,Nat.testBit_xor,Nat.testBit_shiftLeft,
    ←h.2,←Agree.truncate _ _ i v,location _ (by omega),pins]
  by_cases k : 26≤i
  · rw [if_pos (by omega),decide_eq_true k,Bool.true_and,show ((i:Int)-26).toNat=i-26 by omega]
  rw [if_neg (by omega),decide_eq_false k,Bool.false_and,Bool.xor_false]

def diagnostic (x : Row) (m : Fin 6) (j t : Nat) :=
  if t<22*j then run x t else run (inject m (run x (22*j))) (t-22*j)

theorem suffix (x : Row) (m : Fin 6) (j : Nat) :
    (fun t => diagnostic x m j (22*j+t))=run (inject m (run x (22*j))) := by
  funext t
  rw [diagnostic,if_neg (by omega),Nat.add_sub_cancel_left]

theorem trigger (a : Board x) (h : ∀i<j+2,stop x i=false) (m : Fin 6) :
    Release (diagnostic x m j) (22*j) := by
  apply release (m:=m) (by omega)
  · intro t l
    rw [diagnostic,if_pos l]
    exact a.armed.through (k:=2*j) (fun i v => a.before h i (by omega)) (by omega)
  · rw [diagnostic,if_neg (by omega),Nat.sub_self]
    exact injects (prepared a h) m
  rw [suffix]
  exact ordinary _ _

end Rule30.Quick.Stop.Free.Tripwire.Window
