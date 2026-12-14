import Rule30.ForwardCommands

/-!
The selected NOR/OR result first overwrites its own selector ray.
One ordinary forward tick reads that result back to restore the
selector. Another copy appears later on the high data ray. The
two copies agree without any assumption about the preceding rays.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

set_option maxHeartbeats 600000 in
theorem first (q : Triple) (s : Pair) (c : Bool) :
    (Loop.walks q (header s c) 15).x.bit=decideBit s c := by
  rcases q with ⟨x,y,z⟩
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases c <;>
    cases x <;> cases y <;> cases z <;> decide +kernel

variable {x : Tape} {i : Nat} {s : Pair} {c : Bool}

theorem Ready.changes (e : Ready x i s c) :
    passes x 1 (i+14)=decideBit s c := by
  have h := Loop.movement x (header s c) i 15 (track x i) rfl (fun k hk => e.head k (by omega))
  have q := congrArg (fun t => t.x.bit) h
  rw [show i+15=i+14+1 by omega] at q
  exact q.trans (first _ _ _)

variable (s : Pair) (p : List Bool)

theorem overwritten {i m : Nat} (a : i≤m) :
    let t := base 0 i+14
    let x := visible s p m 0
    let y := visible s p m 1
    let z := visible s p m 2
    let u := ports x (base 0 i)
    y t=decideBit u (x t) ∧ atTime y 1 t=x t ∧ y t=z (base 0 i+32) := by
  have h : base 0 i+110≤span 0 i := Nat.le_refl _
  obtain ⟨d,e,f,_⟩ := operates s p a
  have b := launched s p i
  have w : atTime (visible s p m 1) 1 (base 0 i+14)=
      steps (passes (phase (load s p (i+1)) i) 1) 1 (base 0 i+14) := by
    rw [run_eq]
    exact local_steps _ _ (fun j _ _ => archived s p a 1 j (by omega))
  dsimp only
  rw [d,e,f,w,cancel,archived s p a 1 _ (by omega),b.changes,b.read.2]
  exact ⟨rfl,rfl,rfl⟩

theorem restore_probe {i m : Nat} (a : i≤m) (v : Bool) :
    let t := base 0 i+14
    let y := visible s p m 1
    let u := stateAt s p i
    atTime (replace y t v) 1 t=decideBit u v := by
  have w := overwritten s p a
  dsimp only at w ⊢
  have h := w.2.1
  rw [run_eq] at h ⊢
  let t := base 0 i
  let y := visible s p m 1
  let c := mode s p i
  have b := (operates s p a).2.1
  have e := w.1
  rw [(operates s p a).1,b] at e
  rw [b] at h
  change (y (t+14) ^^ (y (t+13) || y (t+12)))=c at h
  change y (t+14)=decideBit (stateAt s p i) c at e
  rw [e] at h
  change ((replace y (t+14) v (t+14)) ^^
    (replace y (t+14) v (t+13) || replace y (t+14) v (t+12)))=_
  rw [replace,if_pos rfl,replace,if_neg (by omega),replace,if_neg (by omega)]
  have aux (u : Pair) (l r k : Bool) : (decideBit u l ^^ k)=l → (r ^^ k)=decideBit u r := by
    rcases u with ⟨a,b⟩
    cases a <;> cases b <;> cases l <;> cases r <;> cases k <;> decide
  exact aux _ _ _ _ h

end Rule30.Twin.Dual.Bank.Gate
