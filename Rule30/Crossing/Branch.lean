import Rule30.Crossing.Route
import Rule30.Crossing.Recode

/-!
A selector computed inside the same Rule 30 orbit. The raw inputs are
two adjacent cells. Eleven ticks later their Boolean function determines
the number of subsequent writes before the moving receiver arrives.
-/
namespace Rule30.PhaseReader.Memory.Route.Branch
open MovingCounter Packet Plan.Packed

def word (u v : Bool) :=
  0x86f9825e76c50ec50ec50ec50ec03 + (u.toNat <<< 95) + (v.toNat <<< 96)

def raw (u v : Bool) : Row := fun i => if i < -78 then false else
  (word u v).testBit (i+78).toNat

def selector (u v : Bool) := (!u && v)

def launch (u v : Bool) := front (raw u v) 11

theorem inputs (u v : Bool) : raw u v 17 = u ∧ raw u v 18 = v := by
  decide +revert +kernel

theorem direct (u v : Bool) (i : Int) (p : i ≠ 17) (q : i ≠ 18) :
    raw u v i = raw false false i := by
  have e : word u v = word false false ^^^
      ((if u then 2^95 else 0) ||| (if v then 2^96 else 0)) := by
    cases u <;> cases v <;> decide
  unfold raw
  split
  · rfl
  rw [e,Nat.testBit_xor,Nat.testBit_or]
  have e95 : (2^95:Nat).testBit (i+78).toNat = false := by
    rw [Nat.testBit_two_pow];simp;omega
  have e96 : (2^96:Nat).testBit (i+78).toNat = false := by
    rw [Nat.testBit_two_pow];simp;omega
  cases u <;> cases v <;>
    simp [e95,e96,Nat.testBit_two_pow,show (i+78).toNat ≠ 95 by omega,
      show (i+78).toNat ≠ 96 by omega, show 95 ≠ (i+78).toNat by omega,
      show 96 ≠ (i+78).toNat by omega]

theorem exterior (u v : Bool) (i : Int) (h : i < -78 ∨ 37 < i) : raw u v i = false := by
  unfold raw
  split
  · rfl
  have small : word u v < 2^116 := by cases u <;> cases v <;> decide
  rw [← Nat.mod_eq_of_lt small, Nat.testBit_mod_two_pow,decide_eq_false (by omega)]
  rfl

private theorem at_tick {x : Row} {w : Nat}
    (h : ∀ i : Nat, x (-78+i) = w.testBit i) (t : Nat) (i : Nat) :
    front x t (-78+i) = (evolve w t).testBit i := by
  have tr : Has x (-78) (i+1+2*t) w := fun j _ => (h j).symm
  have e := tr.after (m:=i+1) t (Nat.le_refl _) i (by omega)
  rw [front,show -(78:Int)+i+t=(-78:Int)+t+i by omega]
  exact e.symm

private theorem sample (u v : Bool) (t i : Nat) :
    front (raw u v) t (-78+i) = (evolve (word u v) t).testBit i := by
  apply at_tick
  intro j
  rw [raw,if_neg (by omega),show (-(78:Int)+j+78).toNat=j by omega]

private theorem same (u v : Bool) (i : Int) (lo : -78 ≤ i)
    (hi : i ≤ 24*↑(selector u v).toNat+4) :
    launch u v i = input 1 true false (selector u v) i := by
  have tab : ∀ a b : Bool, ∀ j : Fin 107,
      j.val ≤ 82+24*(selector a b).toNat →
      (evolve (word a b) 11).testBit j.val = input 1 true false (selector a b) (-78+j.val) := by
    decide +kernel
  let j : Fin 107 := ⟨(i+78).toNat,by cases e : selector u v <;> rw [e] at hi <;> simp at hi <;> omega⟩
  have e : (j.val:Int) = i+78 := by change (↑(i+78).toNat:Int)=i+78;omega
  have z := tab u v j (by omega)
  rw [← sample,e,show -78+(i+78)=i by omega] at z
  exact z

theorem choose (u v : Bool) : Trigger (launch u v) 1 (selector u v).toNat true false true := by
  have h := active (ready 1 true false (selector u v))
  have addr : address (4*1) = -72 := by decide
  constructor
  · constructor <;> rw [atSite,same _ _ _ (by rw [addr];omega) (by rw [addr];omega)]
    · exact h.command.mode
    · exact h.command.at5
    · exact h.command.at4
    · exact h.command.at3
    · exact h.command.at2
    · exact h.command.at1
  · rw [same _ _ _ (by rw [addr];omega) (by rw [addr];omega)]
    exact h.data
  · intro i lo hi
    rw [same _ _ _ (by omega) (by omega)]
    exact h.tape _ lo hi
  · constructor <;> rw [atSite,same _ _ _ (by omega) (by omega)]
    · exact h.marker.low
    · exact h.marker.at1
    · exact h.marker.at2
    · exact h.marker.at3
    · exact h.marker.high

theorem computed (u v : Bool) : run (raw u v) 11 11 = selector u v := by
  have h := same u v 0 (by decide) (by omega)
  exact h.trans (by cases selector u v <;>rfl)

theorem result (u v : Bool) :
    let s := selector u v
    let t := 63+16*s.toNat
    run (raw u v) t (-78+t) = s := by
  intro s t
  have e := (encounter (choose u v) (by decide)).2.2.low
  rw [atSite,Int.add_zero,launch,← combine,show 11+(arrival 1 (selector u v).toNat+4)=t by
    unfold arrival t s;omega] at e
  exact e.trans (by unfold s;cases selector u v <;>rfl)


/-- A common sample beyond both encounters. Only the bit calculated
at tick 11, site 11 is changed in the diagnostic copy. -/
theorem fixed (u v : Bool) :
    let x := raw u v
    let s := selector u v
    run x 286 208 = s ∧
      run (edit (run x 11) 11 (!s)) 275 208 = !s := by
  intro x s
  have normal : run x 286 208 = s := by
    have tab : ∀ a b : Bool, (evolve (word a b) 286).testBit 0 = selector a b := by
      decide +kernel
    exact (sample u v 286 0).trans (tab u v)
  let change := edit (run x 11) 11 (!s)
  have known (i : Nat) :
      change (-67+i) = (evolve (word u v) 11 ^^^ 2^78).testBit i := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=78
    · subst i
      have eq : (evolve (word u v) 11).testBit 78 = s :=
        (sample u v 11 78).symm.trans (computed u v)
      rw [eq]
      cases e : s <;> simp [change,edit,e]
    · have g := sample u v 11 i
      rw [front,show -(78:Int)+i+↑(11:Nat) = -67+i by omega] at g
      rw [show change (-67+i)=run (raw u v) 11 (-67+i) by
        unfold change edit x;rw [if_neg (by omega)],g]
      simp [e,Ne.symm e]
  have run_check : ∀ a b : Bool,
      (evolve (evolve (word a b) 11 ^^^ 2^78) 275).testBit 0 = !selector a b := by
    decide +kernel
  have strip : Has change (-67) 551 (evolve (word u v) 11 ^^^ 2^78) :=
    fun i _ => (known i).symm
  have z := strip.after (m:=1) 275 (by decide) 0 (by decide)
  exact ⟨normal,z.symm.trans (run_check _ _)⟩

end Rule30.PhaseReader.Memory.Route.Branch
