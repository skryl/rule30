import Rule30.FlareLookoutPin

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

variable {x : Row} {k t : Nat}

theorem line (h : Ready x) (g : choose x=false) (l : t≤11) :
    Band (run x t) 103 (141+39*↑t) 12 (pin t) := by
  induction t with
  | zero =>
    have u := beginRoute h
    rw [g] at u
    have v := pinStart ⟨word x 103 12,short x 103 12⟩
    dsimp only at v
    rw [show word x 103 12%2048=word x 103 11 from crop ..] at v
    exact ⟨h.1,v u.2⟩
  | succ t ih =>
    have z := (ih (by omega)).next (fixed (by decide) (pinStep ⟨t,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (141:Int)+39*↑t+39=141+39*↑(t+1:Nat) by omega] at z
    exact z

theorem latched (h : Ready x) (g : choose x=false) :
    choose (run x 11) = (!run x 11 110) := by
  have z := pinEnd ⟨word (run x 11) 103 12,short _ _ _⟩
    (line h g (Nat.le_refl _)).2
  dsimp only at z
  rw [show word (run x 11) 103 12%2048=word (run x 11) 103 11 from crop ..,
    decode,word_bit _ _ (by decide)] at z
  exact z

/-- After the first return, a single ordinary site gives the next command. -/
theorem register (h : Ready x) (g : waiting x (k+1)) :
    releaseAt x (k+1) ↔ run x (11*(k+1)) 110=false := by
  have a : waiting x k := fun j l => g j (by omega)
  have e := Bool.eq_false_iff.mpr (fun p => g k (by omega) ((when h a).mpr p))
  rw [when h g,Nat.mul_succ,run_add,latched (again h a) e,Bool.not_eq_true']

theorem armFlash (h : Ready x) (g : waiting x (k+1))
    (d : run x (11*(k+1)) 110=false) : initialFlash x (11*(k+1)+2) :=
  fast h g ((register h g).mpr d)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
