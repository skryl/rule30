import Rule30.WatchHeadSieveTerminal

/-! The ternary header is different from the two-rule header.
Their effective inputs to every lower ray agree at all times.
The agreement survives a common edit below the interface. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Watched.Control.Motion.Vault (Ray.walk Ray.readout Ray.letter)

def Coupled (x y : Row) (s : Int) :=
  (∀ i<s, x i=y i) ∧ ∃ a b, (a=10 ∧ b=2 ∨ a=13 ∧ b=3) ∧
    Fast.Top x s a ∧ Fast.Top y s b

namespace Coupled
variable {x y : Row} {s : Int}

theorem after (h : Coupled x y s) (t : Nat) :
    Coupled (run x t) (run y t) (s+t) := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    obtain ⟨e,a,b,q,u,v⟩ := ih
    have eq : Ray.letter a=Ray.letter b := by
      rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have g : run x t (s+t)=run y t (s+t) :=
      by simpa using (u 0).trans ((congrArg Prod.fst eq).trans (v 0).symm)
    have f : (run x t (s+t)||run x t (s+t+1))=(run y t (s+t)||run y t (s+t+1)) := by
      have l := congrArg Prod.snd eq
      change (a.testBit 0 || a.testBit 1)=(b.testBit 0 || b.testBit 1) at l
      rw [←u,←u,←v,←v] at l
      simpa using l
    rw [Int.natCast_succ,←Int.add_assoc]
    refine ⟨?_,Ray.walk a 1,Ray.walk b 1,?_,?_,?_⟩
    · intro i p
      have d (j : Int) (l : j≤s+t) : run x t j=run y t j := by
        rcases (show j<s+t ∨ j=s+t by omega) with k|rfl
        · exact e _ k
        exact g
      rw [run,run,Rule30.step,Rule30.step,localRule,localRule,e _ (by omega)]
      by_cases m : i=s+t
      · rw [m,f]
      rw [d _ (by omega),d _ (by omega)]
    · rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    · intro j
      rw [←u.run 1 j,Ruler.frame,←run_add]
      congr 1 <;> omega
    · intro j
      rw [←v.run 1 j,Ruler.frame,←run_add]
      congr 1 <;> omega

theorem edited (h : Coupled x y s) {i : Int} (l : i<s) (b : Bool) :
    Coupled (trial x i b) (trial y i b) s := by
  obtain ⟨e,a,c,p,u,v⟩ := h
  refine ⟨fun j k => by rw [trial,trial,e _ k],a,c,p,?_,?_⟩
  · intro j;rw [trial,if_neg (by omega),u]
  · intro j;rw [trial,if_neg (by omega),v]

theorem fires (h : Coupled x y s) (l : 33<s) (t : Nat) :
    guarded.fires (run x t) ↔ guarded.fires (run y t) := by
  have e (i : Fin guarded.pattern.length) :
      run x t (guarded.start+i.val)=run y t (guarded.start+i.val) :=
    (h.after t).1 _ (by have v : i.val<27 := i.isLt;change (7:Int)+↑i.val<_;omega)
  unfold Detector.fires
  simp only [e]

theorem alarm (h : Coupled x y s) (l : 33<s) :
    guarded.eventually x ↔ guarded.eventually y := exists_congr (h.fires l)

end Coupled

theorem paired (b : Bool) : Coupled (start [b]) (Driven.start [b]) 60 := by
  refine ⟨?_,10,2,.inl ⟨rfl,rfl⟩,?_,?_⟩
  · intro i l
    by_cases q : i≤0
    · rw [show i=0-↑(-i).toNat by omega,wall,Driven.wall]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [start,Driven.start,station,station,waiting,waiting,Watched.Control.launch,Watched.Control.launch,Watched.Control.right,Watched.Control.right]
    have m : seed (charge [b])%2^59=seed (Driven.charge [b])%2^59 := by cases b <;> decide +kernel
    have k := congrArg (fun u : Nat => u.testBit j) m
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<59),Bool.true_and] using k
  · have h := (top [b]).higher 14
    rw [show roof [b]>>>14=10 by cases b <;> decide +kernel] at h
    exact h
  have h := (Driven.top [b]).higher 14
  rw [show Driven.roof [b]>>>14=2 by cases b <;> decide +kernel] at h
  exact h

theorem heard : Report (start [true]) 3036 :=
  ⟨((paired true).fires (by decide) _).mpr Driven.first.1,
    fun j h e => Driven.first.2 _ h (((paired true).fires (by decide) _).mp e)⟩

theorem silent : ¬guarded.eventually (start [false]) :=
  fun p => Driven.outcome .zero (((paired false).alarm (by decide)).mp p)

theorem send (b : Bool) :
    guarded.eventually (trial (run (start [true]) 196) 242 b) ↔ b=false := by
  rw [(((paired true).after 196).edited (i:=242) (by decide) b).alarm (by decide),
    ←Driven.mounted]
  exact Driven.send b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
