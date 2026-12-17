import Rule30.LampSpinePath

/-!
The same path on the remote row. A listener can start at any
literal hit, including a late one. Restarting on the next hit
returns exactly the suffix of the path obtained on the earlier run.
-/
namespace Rule30.Quick.LampSpine
open LampLoop (alter)
open LampRelay (literal)
open Seven.Jump (saved)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

variable {u : Row} {a b : Int} {n : Nat}

theorem suffix (p : follow u n=1) (k : Nat) :
    follow (run u (8*n)) k=follow u (n+k) := by
  induction k with
  | zero => exact p.symm
  | succ k ih =>
    rw [show n+(k+1)=n+k+1 by omega,follow,follow,ih,←run_add,Nat.mul_add]

theorem Infinite.restart (p : Infinite u) (t : Nat) (e : literal.fires (run u t)) :
    ∃ n, t=8*n ∧ ∀ k, follow (run u (t+8)) k=follow u (n+1+k) := by
  obtain ⟨i,rfl,v⟩ := (p.every t).mp e
  exact ⟨i,rfl,by rw [show 8*i+8=8*(i+1) by omega];exact suffix v⟩

/-- The receiver changes within the pass. Returning its earlier
value at the boundary is therefore a single-cell reversal. -/
theorem Link.restore (p : Link u a b) :
    ∃ t, 0<t ∧ t<8 ∧ alter b (run u 8) b=run u t b ∧
      run (alter a u) 8 b=run u t b := by
  obtain ⟨t,l,r,d⟩ := p.changed
  have e := p.effect
  refine ⟨t,l,r,?_⟩
  rw [alter,if_pos rfl]
  exact (show ∀ x y z : Bool, y≠x → x≠z → (!x)=y ∧ z=y by decide) _ _ _ d e

/-- The intervening site b belongs to both eight-tick dependences.
Reversing the source eight ticks earlier also changes the literal
and the later low return directly, with no change made at b. -/
theorem Infinite.double (p : Infinite u) (n : Nat)
    (e : literal.fires (run u (8*(n+1)))) :
    let v := run u (8*n)
    let a := follow u n
    let b := follow u (n+1)
    LampRail.Decision v ∧ Hit (run v 8) b ∧
      ¬literal.fires (run (alter a v) 8) ∧ LampTwice.Output (run (alter a v) 7) False ∧
      (∃ t, 0<t ∧ t<8 ∧ alter b (run v 8) b=run v t b ∧
        run (alter a v) 8 b=run v t b) := by
  have d := (p.path (n+1)).current e
  rw [Nat.mul_succ,run_add] at e d
  have r := (p.path n).coming e
  exact ⟨r.1,d,r.2.1,r.2.2,(p.path n).restore⟩

variable (d : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

/-- A literal on the remote layout always gives a valid starting
point exactly eight ticks later, independent of earlier readings. -/
theorem remote {t : Nat}
    (e : literal.fires (run ((LampRelay.code d g).row (a::b::w)) t)) :
    Infinite (run ((LampRelay.code d g).row (a::b::w)) (t+8)) := by
  rw [LampRelay.encoded] at e ⊢
  obtain ⟨y,i,rfl,m⟩ := (LampRelay.low d g a b (saved w) t).mp e
  have h := LampRelay.ready d g a b (saved w)
  rw [show LampRelay.launch d+8*i+8=LampRelay.launch d+8*(i+1) by omega,
    LampRelay.input,←LampRelay.shift,(LampRelay.agrees g a b).mpr y,LampRelay.active,h.round]
  exact infinite (initial (h.stable i) ((LampNand.zero_iff _).mp m))

theorem listening (r : Nat) :
    let z := (LampRelay.code d g).row (a::b::w)
    Program.value g a b=true ↔
      ∃ t, r≤t ∧ t<max r (4263+70*d)+1208 ∧ literal.fires (run z t) ∧
        Infinite (run z (t+8)) := by
  dsimp only
  constructor
  · intro y
    obtain ⟨t,l,h,e,_⟩ := (LampRail.listening d g a b w r).mp y
    exact ⟨t,l,h,e,remote d g a b w e⟩
  rintro ⟨t,_,_,e,_⟩
  exact (LampRelay.detects d g a b w).mp ⟨t,e⟩

end Rule30.Quick.LampSpine
