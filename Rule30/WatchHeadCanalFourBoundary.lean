import Rule30.WatchHeadCanalTwo

/-! A period-four header restricts how a raw program can be changed.
This file checks the small temporal boundary at its western end. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four

structure Gate where
  m2 : Bool
  m1 : Bool
  h : Bool
  u : Bool
  v : Bool
  deep : Bool
  deriving DecidableEq

structure Surface where
  m6 : Bool
  m5 : Bool
  m4 : Bool
  m3 : Bool
  gate : Gate

def Gate.next (g : Gate) : Gate :=
  ⟨localRule g.m2 g.m1 g.h,localRule g.m1 g.h g.u,(if g.deep then g.h ^^ g.u else localRule g.h g.u g.v),
    g.v,g.u,g.deep⟩

def Surface.next (s : Surface) : Surface :=
  ⟨localRule s.m6 s.m5 s.m4,localRule s.m5 s.m4 s.m3,
    localRule s.m4 s.m3 s.gate.m2,localRule s.m3 s.gate.m2 s.gate.m1,s.gate.next⟩

def Gate.walk (g : Gate) : Nat → Gate
  | 0 => g
  | i+1 => (g.walk i).next

def Surface.walk (s : Surface) : Nat → Surface
  | 0 => s
  | i+1 => (s.walk i).next

def Surface.score (s : Surface) : Nat :=
  let q := s.walk 8
  if q.gate.m1≠s.gate.m1 then 1 else
  if q.gate.m2≠s.gate.m2 then 2 else
  if q.m3≠s.m3 then 3 else
  if q.m4≠s.m4 then 4 else
  if q.m5≠s.m5 then 5 else
  if q.m6≠s.m6 then 6 else 7

def Gate.read (g : Gate) := (g.m2,g.m2 || g.m1)

set_option maxHeartbeats 120000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem Gate.cycle (g : Gate) : g.walk 16=g := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  have h : ∀ a b c d e f : Bool, (Gate.mk a b c d e f).walk 16=Gate.mk a b c d e f := by decide +kernel
  exact h a b c d e f

private theorem check :
    ∀ m n a b c d h u v z U V Z : Bool,
    let s := Surface.mk m n a b ⟨c,d,h,u,v,z⟩
    let q := Surface.mk m n a b ⟨c,d,h,U,V,Z⟩
    (z=true → u≠v) → (Z=true → U≠V) → (z=true → Z=true → u=U) →
    s.score=q.score → ∀ i : Fin 16, (s.gate.walk i.val).read=(q.gate.walk i.val).read := by
  decide +kernel

theorem Gate.repeat (g : Gate) (i : Nat) : g.walk i=g.walk (i%16) := by
  have f (j : Nat) : g.walk (16+j)=g.walk j := by
    induction j with
    | zero => exact g.cycle
    | succ j h => rw [←Nat.add_assoc,Gate.walk,Gate.walk,h]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<16
    · rw [Nat.mod_eq_of_lt l]
    calc
      g.walk i = g.walk (i-16) := by
        rw [←f (i-16),show 16+(i-16)=i by omega]
      _ = g.walk ((i-16)%16) := ih _ (by omega)
      _ = g.walk (i%16) := by rw [←Nat.mod_eq_sub_mod (by omega : 16≤i)]

theorem linked {s q : Surface}
    (m : s.m6=q.m6) (n : s.m5=q.m5) (a : s.m4=q.m4) (b : s.m3=q.m3)
    (c : s.gate.m2=q.gate.m2) (d : s.gate.m1=q.gate.m1) (h : s.gate.h=q.gate.h)
    (l : s.gate.deep=true → s.gate.u≠s.gate.v)
    (r : q.gate.deep=true → q.gate.u≠q.gate.v)
    (both : s.gate.deep=true → q.gate.deep=true → s.gate.u=q.gate.u)
    (p : s.score=q.score)
    (i : Nat) : (s.gate.walk i).read=(q.gate.walk i).read := by
  rw [Gate.repeat,Gate.repeat q.gate]
  obtain ⟨x,y,f,g,⟨k,j,o,u,v,z⟩⟩ := s
  obtain ⟨X,Y,F,G,⟨K,J,O,U,V,Z⟩⟩ := q
  dsimp only at m n a b c d h
  subst X Y F G K J O
  exact check x y f g k j o u v z U V Z l r both p ⟨i%16,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
