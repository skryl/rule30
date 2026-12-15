import Rule30.WatchHeadSieveRear

/-! Before the fixed Queue launch the rightmost one advances towards
the stationary detector. Site 27 alone excludes all but the last
36 ticks. Site 24 excludes the raw contact except in the last 39.
Those remaining ticks use a finite calculation on each
of the two backwards moving rays, independent of the earlier count. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Watched.Control.Motion.Vault (Ray.walk)

private def inverse (y : Nat) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => inverse y n (y ^^^ (a >>> 1 ||| a >>> 2))

private def crop (b : Bool) := seed (charge [b]) >>> 6

private def earlyWord (b : Bool) : Nat → Nat
  | 0 => crop b
  | n+1 => inverse (earlyWord b n) 57 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem screen (b : Bool) : ∀ n : Fin 39,
    let d := n.val+1
    let w := earlyWord b d
    Ray.walk w d=crop b ∧
    (¬∀ i : Fin 27, w.testBit (d+i.val)=(0x12ae8f:Nat).testBit i.val) ∧
    ((∀ i : Fin raw.pattern.length, w.testBit (d+15+i.val)=raw.pattern.get i) ↔
      b=false ∧ d=2) := by
  cases b <;> decide +kernel

private theorem corner (b : Bool) : Fast.Top (start [b]) 7 (crop b) := by
  intro i
  change Watched.Control.build (Watched.Control.ground 0) (seed (charge [b])) (7+↑i)=_
  rw [show (7:Int)+↑i=1+↑(6+i:Nat) by omega,Watched.Control.right,crop,Nat.testBit_shiftRight]

theorem clear {x : Row} {d : Nat} {b : Bool}
    (h : run x d=start [b]) (f : ∀ i>(63:Int)-↑d,x i=false) (e : 0<d) :
    ¬guarded.fires x := by
  intro m
  by_cases p : 36<d
  · have u : x 27=true := m ⟨20,by decide⟩
    rw [f _ (by omega)] at u
    contradiction
  have q := screen b ⟨d-1,by omega⟩
  dsimp only at q
  rw [show d-1+1=d by omega] at q
  obtain ⟨a,v,_⟩ := q
  apply v
  intro i
  have w := backTop (w:=earlyWord b d) (t:=d) (s:=7) f (by rw [h,a];exact corner b)
  have u : x (7+↑i.val)=(0x12ae8f:Nat).testBit i.val := by
    have z := m ⟨i.val,i.isLt⟩
    simpa only [guarded,List.get_eq_getElem,List.getElem_ofFn] using z
  rw [←w,show (7:Int)-↑d+↑(d+i.val:Nat)=7+↑i.val by omega,u]

theorem rawContact {x : Row} {d : Nat} {b : Bool}
    (h : run x d=start [b]) (f : ∀ i>(63:Int)-↑d,x i=false) (e : 0<d) :
    raw.fires x ↔ b=false ∧ d=2 := by
  by_cases p : 39<d
  · refine iff_of_false ?_ (by omega)
    intro m
    have u : x 24=true := m ⟨2,by decide⟩
    rw [f _ (by omega)] at u
    contradiction
  have q := screen b ⟨d-1,by omega⟩
  dsimp only at q
  rw [show d-1+1=d by omega] at q
  obtain ⟨a,_,v⟩ := q
  have w := backTop (w:=earlyWord b d) (t:=d) (s:=7) f (by rw [h,a];exact corner b)
  have u (i : Fin raw.pattern.length) :
      (earlyWord b d).testBit (d+15+i.val)=x (raw.start+↑i.val) := by
    rw [←w]
    congr 1
    change _=(22:Int)+_
    omega
  simp only [u] at v
  exact v

theorem silentBefore (k : Nat) (b : Bool) (t : Nat) (h : t<16*k) :
    ¬guarded.fires (run (past k b) t) := by
  apply clear (d:=16*k-t) (b:=b)
  · rw [←run_add,Nat.add_sub_of_le (by omega),(rewound _ _).1]
  · intro i l
    exact (rewound k b).2 _ (by omega) _ (by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
