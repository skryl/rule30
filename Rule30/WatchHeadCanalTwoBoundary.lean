import Rule30.WatchHeadCanalForkResult

/-! A period-two header restricts how a raw program can be changed.
This file checks the small temporal boundary at its western end. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Two

structure Gate where
  m2 : Bool
  m1 : Bool
  h : Bool
  u : Bool
  v : Bool
  deriving DecidableEq

structure Surface where
  m4 : Bool
  m3 : Bool
  gate : Gate

def Gate.next (g : Gate) : Gate :=
  ⟨localRule g.m2 g.m1 g.h,localRule g.m1 g.h g.u,localRule g.h g.u g.v,g.v,g.u⟩

def Surface.next (s : Surface) : Surface :=
  ⟨localRule s.m4 s.m3 s.gate.m2,localRule s.m3 s.gate.m2 s.gate.m1,s.gate.next⟩

def Gate.walk (g : Gate) : Nat → Gate
  | 0 => g
  | i+1 => (g.walk i).next

def Surface.walk (s : Surface) : Nat → Surface
  | 0 => s
  | i+1 => (s.walk i).next

def Surface.score (s : Surface) : Nat :=
  let q := s.walk 4
  if q.gate.m1≠s.gate.m1 then 1 else
  if q.gate.m2≠s.gate.m2 then 2 else
  if q.m3≠s.m3 then 3 else
  if q.m4≠s.m4 then 4 else 5

def Gate.read (g : Gate) := (g.m2,g.m2 || g.m1)

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem Gate.cycle (g : Gate) : g.walk 8=g := by
  obtain ⟨a,b,c,d,e⟩ := g
  have h : ∀ a b c d e : Bool, (Gate.mk a b c d e).walk 8=Gate.mk a b c d e := by decide +kernel
  exact h a b c d e

private theorem check :
    ∀ a b c d h u v U V : Bool,
    let s := Surface.mk a b ⟨c,d,h,u,v⟩
    let q := Surface.mk a b ⟨c,d,h,U,V⟩
    s.score=q.score → ∀ i : Fin 8, (s.gate.walk i.val).read=(q.gate.walk i.val).read := by
  decide +kernel

theorem Gate.repeat (g : Gate) (i : Nat) : g.walk i=g.walk (i%8) := by
  have f (j : Nat) : g.walk (8+j)=g.walk j := by
    induction j with
    | zero => exact g.cycle
    | succ j h => rw [←Nat.add_assoc,Gate.walk,Gate.walk,h]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<8
    · rw [Nat.mod_eq_of_lt l]
    calc
      g.walk i = g.walk (i-8) := by
        rw [←f (i-8),show 8+(i-8)=i by omega]
      _ = g.walk ((i-8)%8) := ih _ (by omega)
      _ = g.walk (i%8) := by rw [←Nat.mod_eq_sub_mod (by omega : 8≤i)]

theorem linked {s q : Surface}
    (a : s.m4=q.m4) (b : s.m3=q.m3) (c : s.gate.m2=q.gate.m2)
    (d : s.gate.m1=q.gate.m1) (h : s.gate.h=q.gate.h) (p : s.score=q.score)
    (i : Nat) : (s.gate.walk i).read=(q.gate.walk i).read := by
  rw [Gate.repeat,Gate.repeat q.gate]
  obtain ⟨f,g,⟨k,l,m,u,v⟩⟩ := s
  obtain ⟨F,G,⟨K,L,M,U,V⟩⟩ := q
  dsimp only at a b c d h
  subst F G K L M
  exact check f g k l m u v U V p ⟨i%8,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Two
