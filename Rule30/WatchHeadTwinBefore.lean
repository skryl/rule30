import Rule30.WatchHeadTwinAlarm

/-! The same nine-cell detector stays clear through every prepared
prefix length. The unguarded 01 can occur during that prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Watched.Control.Motion.Vault (Ray.walk)
open Sieve.Blocks (backTop)

private def base (p : Key) := 104+2^8*pack (load p)

private theorem crop (p : Key) : Fast.Top (start p) (-7) (base p) := by
  intro i
  rw [base,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : 104<2^8)]
  split
  · rename_i l
    have a : ∀ j : Fin 8,
        Watched.Control.ground 0 (7-j.val)=(104:Nat).testBit j.val := by decide +kernel
    rw [show (-7:Int)+↑i=0-↑(7-i:Nat) by omega,wall]
    exact a ⟨i,l⟩
  rw [start,installed,show (-7:Int)+↑i=1+↑(i-8:Nat) by omega,Watched.Control.right]

private def backward (y : Nat) : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => backward y n (y ^^^ (a >>> 1 ||| a >>> 2))

private def wordAt (p : Key) : Nat → Nat
  | 0 => base p
  | n+1 => backward (wordAt p n) 78 0

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem screen (p : Key) : ∀ n : Fin 69,
    let d := n.val+1
    let w := wordAt p d
    Ray.walk w d=base p ∧
    ¬∀ i : Fin alarm.pattern.length, w.testBit (d+i.val)=alarm.pattern.get i := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem clear {x : Row} {d : Nat} {p : Key}
    (h : run x d=start p) (f : ∀ i>(70:Int)-↑d,x i=false) (e : 0<d) :
    ¬alarm.fires x := by
  intro m
  by_cases q : 69<d
  · have w : x 1=true := m ⟨8,by decide⟩
    rw [f _ (by omega)] at w
    contradiction
  have q := screen p ⟨d-1,by omega⟩
  dsimp only at q
  rw [show d-1+1=d by omega] at q
  obtain ⟨a,v⟩ := q
  apply v
  intro i
  have w := backTop (w:=wordAt p d) (t:=d) (s:=-7) f (by rw [h,a];exact crop p)
  rw [←w,show (-7:Int)-↑d+↑(d+i.val:Nat)=-7+↑i.val by omega]
  exact m i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
