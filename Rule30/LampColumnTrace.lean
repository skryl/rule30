import Rule30.LampColumnArrival

/-!
We need only the two protected strips before routing, then the router
itself. The last sample before routing is left unconstrained. In all
other slots a finite prefix of the simulated tape fixes both probes.
-/
namespace Rule30.Quick.LampColumn

open Seven (Seen strip0 base)
open Seven.Jump (time schedule)
open LampRelay (initial choice address control station)

set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

private def firstWord := Seven.tile 0 >>> 1 ||| strip0.bits <<< 14
private def lastWord := strip0.bits >>> 1
private def guarded (y k : Nat) (f : Decade.Schedule) : Nat → Nat
  | 0 => k
  | i+1 => trim (Decade.word y f i) (guarded y k f i)

private theorem still {x y k : Nat} (p : Agree x y k) (f : Decade.Schedule) (i : Nat) :
    Agree (Decade.word x f i) (Decade.word y f i) (guarded y k f i) := by
  induction i with
  | zero => exact p
  | succ i ih => exact ih.forward _

private theorem advance {x y k d : Nat} (l : d%7=0)
    (p : Agree (Decade.word x schedule d) y k) (i : Nat) :
    Agree (Decade.word x schedule (d+i)) (Decade.word y schedule i)
      (guarded y k schedule i) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    have c : schedule (d+i)=schedule i := by
      unfold schedule base
      rw [show (d+i)%7=i%7 by omega]
    rw [←Nat.add_assoc,Decade.word,c]
    exact ih.forward _

private theorem keptFirst : ∀ i : Fin 70,
    14≤guarded firstWord 61 schedule i.val ∧ ∀ q : Bool,
      (Decade.word firstWord schedule i.val).testBit (station q)=
        base i.val (1+↑(station q)) := by decide +kernel

private theorem keptLast : ∀ i : Fin 69,
    14≤guarded lastWord 46 schedule i.val := by decide +kernel

private theorem keptRoute : ∀ p : Bool, ∀ i : Fin 21,
    14≤guarded (payload p) (length p) control i.val := by decide +kernel

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

private theorem first (p : choice g a b=true) :
    Agree (Decade.word (LampRelay.load n g a b u) schedule (time n-140)) firstWord 61 := by
  have h := (arriving n g a b p).1
  intro i hi
  rw [before _ _ _ _ _ _ _ (by omega) (by unfold time;omega)]
  by_cases l : i<14
  · rw [h.before _ (by omega)]
    exact (show ∀ j : Fin 14, base 0 (1+↑j.val)=firstWord.testBit j.val by
      decide +kernel) ⟨i,l⟩
  rw [show (1:Int)+↑i=15+↑(i-14:Nat) by omega,h.inside _ (by change _<47;omega)]
  exact (show ∀ j : Fin 61, 14≤j.val →
      strip0.bits.testBit (j.val-14)=firstWord.testBit j.val by decide +kernel) ⟨i,hi⟩ (Nat.le_of_not_lt l)

private theorem last (p : choice g a b=true) :
    Agree (Decade.word (LampRelay.load n g a b u) schedule (time n-70)) lastWord 46 := by
  have h := (arriving n g a b p).2
  intro i hi
  rw [before _ _ _ _ _ _ _ (by omega) (by unfold time;omega),
    show (1:Int)+↑i=0+↑(1+i:Nat) by omega,h.inside _ (by change _<47;omega),
    lastWord,Nat.testBit_shiftRight]

/-- Timeline starting 147 ticks before routing, in the source coordinates. -/
def sample (p q : Bool) (i : Nat) :=
  if i<147 then
    if i<77 ∨ p=false then base i (1+↑(station q))
    else (Decade.word lastWord schedule (i-77)).testBit (station q)
  else (Decade.word (payload p) control (i-147)).testBit (station q)

theorem tile (t : Nat) (h : t+140<time n) (q : Bool) :
    run (initial n g a b u) t (1+↑(station q))=base t (1+↑(station q)) := by
  have m := LampRelay.limits q
  rw [eastBit _ _ _ _ _ _ _ (by omega),before _ _ _ _ _ _ _ (by omega) (by omega),
    early _ _ _ _ _ (Or.inl h) _ (by omega)]

theorem trace (q : Bool) (i : Nat) (k : i<168) (z : i≠146) :
    run (initial n g a b u) (time n-147+i) (1+↑(station q))=sample (choice g a b) q i := by
  have l : 4242≤time n := by unfold time;omega
  have ph : time n%7=0 := by unfold time;omega
  have m := LampRelay.limits q
  rw [sample]
  split
  · next e =>
      rw [eastBit _ _ _ _ _ _ _ (by omega)]
      by_cases low : i<7 ∨ choice g a b=false
      · rw [if_pos (low.imp_left (by omega)),before _ _ _ _ _ _ _ (by omega) (by omega),
          early _ _ _ _ _ (low.imp (by omega) (fun p => ⟨p,by omega⟩)) _ (by omega),base,base,
          show (time n-147+i)%7=i%7 by omega]
      have t : choice g a b=true := by simpa using (not_or.mp low).2
      split
      · next early =>
          have k := early.resolve_right (not_or.mp low).2
          obtain ⟨bnd,eq⟩ := keptFirst ⟨i-7,by omega⟩
          dsimp only at bnd eq
          rw [show time n-147+i=time n-140+(i-7) by omega]
          refine (advance (by omega) (first n g a b u t) (i-7) _ (by omega)).trans ?_
          rw [eq q,base,base,show (i-7)%7=i%7 by omega]
      next late =>
        have bnd := keptLast ⟨i-77,by omega⟩
        dsimp only at bnd
        rw [show time n-147+i=time n-70+(i-77) by omega]
        exact advance (by omega) (last n g a b u t) (i-77) _ (by omega)
  next e =>
    have bnd := keptRoute (choice g a b) ⟨i-147,by omega⟩
    dsimp only at bnd
    rw [show time n-147+i=time n+(i-147) by omega,run_add,LampRelay.arrives,
      (LampRelay.accepts (LampRelay.data n g a b u)).run _ _ (by omega),Decade.east]
    exact still (extended n g a b u) control (i-147) _ (by omega)

end Rule30.Quick.LampColumn
