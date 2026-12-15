import Rule30.HiddenTileSirenSync

/-! A terminal row in any of the fourteen phases. The nine
extra bits allow recovery in the middle of a phase, before
nine full ticks have elapsed. -/
namespace Rule30.HiddenTile.Siren
open Restart (Matches pushStep)
open Ruler (frame)

def endRow (p : Nat) : Row := fun i =>
  if i≤87 then field p i else decide (i%2=1)

def Started (p : Nat) (x : Row) := Matches x (endRow p) 108
def Active (p : Nat) (x : Row) :=
  ∀ t i, i≤87 → run x t i=field (p+t) i

variable {x : Row} {p : Nat}

theorem earlyPin (s : Started p x) (t : Nat) (l : t<9)
    (h : ∀ u : Nat, u<t → run x u 87=true) :
    run x t 88=false := by
  have first : Strip x 88 9 170 := by
    have e : ∀ i : Fin 9, decide (((88:Int)+↑i.val)%2=1)=(170:Nat).testBit i.val := by
      decide +kernel
    intro i hi
    rw [s _ (by omega),endRow,if_neg (by omega)]
    exact e ⟨i,hi⟩
  have g (u : Nat) (hu : u≤t) :
      Strip (run x u) 88 (9-u) (Restart.advance 170 u) := by
    induction u with
    | zero => exact first
    | succ u ih =>
      rw [show 9-(u+1)=9-u-1 by omega]
      exact pushStep (b:=87) (ih (by omega)) (h u (by omega))
  have e : ∀ t : Fin 9, (Restart.advance 170 t.val).testBit 0=false := by decide +kernel
  exact (g t (by omega) 0 (by omega)).trans (e ⟨t,l⟩)

theorem activate (s : Started p x) : Active p x := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      intro i hi
      rw [run,s _ (by omega),endRow,if_pos hi]
      rfl
    | succ t =>
      intro i hi
      rw [←Nat.add_assoc]
      by_cases l : i<87
      · rw [moves _ _ l,run,step,step,ih t (by omega) _ (by omega),
          ih t (by omega) _ hi,ih t (by omega) _ (by omega)]
      rw [show i=87 by omega,run,step,(last (p+t)).2,
        show (87:Int)-1=86 by decide,show (87:Int)+1=88 by decide,
        ih t (by omega) 86 (by decide),ih t (by omega) 87 (by decide)]
      by_cases early : (p+t)%14<13
      · rw [(last (p+t)).1,decide_eq_true early]
        rfl
      have a (u : Nat) (lo : t≤u+9) (hi : u<t) : run x u 87=true := by
        rw [ih _ (by omega) _ (by decide),(last _).1,decide_eq_true (by omega)]
      by_cases lt : t<9
      · rw [earlyPin s t lt (fun u h => a _ (by omega) h)]
      have r := pin x (t-9) (by intro u hu;exact a _ (by omega) (by omega))
      rw [show t-9+9=t by omega] at r
      rw [r]

theorem Active.reset (s : Active p x) : Active p (run x 14) := by
  intro t i hi
  rw [←run_add,s _ _ hi,same (s:=p+t) (by omega)]

theorem Active.silent (s : Active p x) (t : Nat) :
    ¬Curtain.detector.fires (run x t) := by
  intro bad
  rw [Curtain.fires] at bad
  apply low ⟨(p+t)%14,by omega⟩
  intro i
  have z := bad (149+i.val) (by omega)
  rw [frame,show (-170:Int)-↑t+↑(149+i.val)+↑t= -21+↑i.val by omega,
    s _ _ (by omega),modulo (p+t)] at z
  exact z

theorem off : ∀ t : Fin 14, t.val≠12 → ¬∀ i : Fin 13,
    field t.val (-12+↑i.val)=Pace.mark.testBit i.val := by decide +kernel

theorem Active.exact (s : Active p x) (t : Nat) :
    Balance.detector.fires (run x t) ↔ (p+t)%14=12 := by
  rw [Balance.fires]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply off ⟨(p+t)%14,by omega⟩ bad
    intro i
    have z := h i.val i.isLt
    rw [frame,show (-12:Int)-↑t+↑i.val+↑t= -12+↑i.val by omega,
      s _ _ (by omega),modulo (p+t)] at z
    exact z
  intro e i hi
  rw [frame,show (-12:Int)-↑t+↑i+↑t= -12+↑i by omega,
    s _ _ (by omega),same (s:=12) e]
  exact pulse ⟨i,hi⟩

namespace Entry
def goal : Nat → Nat
  | 0 => 0x2aaaab605c22d523e58c2ed0af4584eab14188867e43ff46fe6ae2edefab7cdbc56
  | 1 => 0x2aaaa930c67655f43cd66259a16ccf2a9b62ddcb83e4016a03aa362420a907486d2
  | 2 => 0x2aaaafd96b93d4164753b7ceb32771eae9364478c43e032b04ab537e71af897ca5e
  | 3 => 0x2aaaa04f28fc5633e95c90729df91a2a2fd3ee8d6e4305e98fa95d039aa0df07bc2
  | 4 => 0x2aaab0f1ed06d35c2f47f89ee40fab6b605c22d523e58c2ed0af4584eab14188867
  | 5 => 0x2aaa991a258a5d4661680de23e10a92930c67655f43cd66259a16ccf2a9b62ddcb8
  | 6 => 0x2aaaefab7cdbc56bb32c14374339afefd96b93d4164753b7ceb32771eae9364478c
  | 7 => 0x2aaa20a907486d289de6365165cea0204f28fc5633e95c90729df91a2a2fd3ee8d6
  | 8 => 0x2aab71af897ca5ede43b53db3c72b070f1ed06d35c2f47f89ee40fab6b605c22d52
  | 9 => 0x2aa91aa0df07bc243e495c49c69e98991a258a5d4661680de23e10a92930c67655f
  | 10 => 0x2aafaab14188867e43ff46fe6ae2edefab7cdbc56bb32c14374339afefd96b93d41
  | 11 => 0x2aa0aa9b62ddcb83e4016a03aa362420a907486d289de6365165cea0204f28fc563
  | 12 => 0x2ab1aae9364478c43e032b04ab537e71af897ca5ede43b53db3c72b070f1ed06d35
  | 13 => 0x2a9aaa2fd3ee8d6e4305e98fa95d039aa0df07bc243e495c49c69e98991a258a5d4
  | _ => 0

def start : Nat → Nat
  | 0 => 0xcd7757522eec26c81206014f5301c644c5b39e9cf389cc7ebfa1030afeb92c8d59
  | 1 => 0xcd7770b2532745ca0e16fdc5e50067033f63f3865fa96195840940bfa6bcf7fd2e
  | 2 => 0xcd77067e707094f4ac8891860fcb3bdee4354ee628310b5cfac03b4ddf2e236b07
  | 3 => 0xcd7782a1f24e92453f712a31b86dfcf7aa3067372413dd545ac8eeffaa81586de3
  | 4 => 0xcd769fc5d55958dca65dd9c644ea9391e67c1f024b0c1aa28aeeeb6bf3868aa984
  | 5 => 0xcd758d6b9cbb108e08575704addecf62cc718c3e5f054afb32c85050997185bc67
  | 6 => 0xcd72600e3e02b10980c7afd88315b31a84feeceb3796dae0ea54fc3f58d1969cee
  | 7 => 0xcd7d9778d78ccebe226a08a466a2f175af731795ed04f248397e6afd241beec4b2
  | 8 => 0xcd66e0ae55fca269caccf0d53fdae341bb000d80db8396a0cdfa434e2b6bc5ce63
  | 9 => 0xcd4c7b58d9752821cedb5555c2aec09a9982eecdaa7d7c6d905c3c2812242e632c
  | 10 => 0xcd15373be8419ef81d469bd1e696f80c27d5e13806122e93ef89d1c6900dae1ed0
  | 11 => 0xcdce15972551f3476b942953dcff7c5004a352ea6c71e9ae5d746eb83fbc8a9560
  | 12 => 0xccd8e75ffff3bd712730ff4b0c5676743ffb33132b7020ca9084587efc06799bb3
  | 13 => 0xcf6d702a2d9c7998c7dc642bd7488a40e31448fa2fae67b57678791c96b66f3d37
  | _ => 0
end Entry
end Rule30.HiddenTile.Siren
