import Rule30.ForwardLoomBeaconContact

/-! A finite certificate may move its boundary east by whole
41-cell stations if the intervening periodic prefix has recovered. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay ground field)
open Canal.Compare (slab intact)
open Watched.Control.Seven.Edge.Sound.Port (West)

def terrain (p i : Nat) := slab.testBit ((-(↑i:Int)-41*↑p-1)%533).toNat
def recovers (p n z : Nat) :=
  ∀ i : Fin (41*n),z.testBit (41*n-i.val-1)=terrain p i.val

theorem behind (p n i : Nat) : ground p (i+41*n)=ground (p+n) i := by
  unfold ground
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [show i+41*(n+1)=i+41*n+41 by omega,Canal.skew]
    rw [show p+(n+1)=p+1+n by omega]
    exact ih _

theorem lookup (p i : Nat) : ground p i=terrain p i := by
  have q := intact 0 (i+41*p)
  rw [behind,Nat.zero_add] at q
  rw [←q,Canal.Compare.base,Canal.Compare.origin,terrain,
    show (533:Int)*↑(0:Nat)-↑(i+41*p:Nat)-1= -↑i-41*↑p-1 by omega]

variable {t u n p z w k : Nat} {b : Int} {x y : Row}

theorem extend (e : t%13=(p+n)%13) (a : recovers p n z) :
    lay b t z=lay (b+↑(41*n:Nat)) p (z>>>(41*n)) := by
  funext j
  by_cases h : j≤b+↑(41*n:Nat)
  · obtain ⟨i,rfl⟩ : ∃ i : Nat, j=b+↑(41*n:Nat)-↑i :=
      ⟨(b+↑(41*n:Nat)-j).toNat,by omega⟩
    rw [Canal.lower]
    by_cases v : i<41*n
    · rw [show b+↑(41*n:Nat)-↑i=b+1+↑(41*n-i-1:Nat) by omega,Canal.upper,lookup]
      exact a ⟨i,v⟩
    rw [show b+↑(41*n:Nat)-↑i=b-↑(i-41*n:Nat) by omega,
      ((Canal.lower b t z).phase e),←behind,show i-41*n+41*n=i by omega]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=b+↑(41*n:Nat)+1+↑i :=
    ⟨(j-(b+↑(41*n:Nat))-1).toNat,by omega⟩
  rw [Canal.upper,Nat.testBit_shiftRight,
    show b+↑(41*n:Nat)+1+↑i=b+1+↑(41*n+i:Nat) by omega,Canal.upper]

theorem calculate (a : Canal.inspect (fun _ r => r==w) u t z=true)
    (e : (t+u)%13=(p+n)%13) (q : recovers p n w) (l : w>>>(41*n)=k) (b : Int) :
    run (lay b t z) u=lay (b+↑(41*n:Nat)) p k := by
  obtain ⟨_,v,h,r⟩ := Canal.inspected a b
  have g : v=w := beq_iff_eq.mp h
  rw [r,g,extend e q,l]

theorem output (a : Canal.inspect Canal.sends u t z=true)
    (v : West (lay b t z) x (b+↑u+16)) :
    Canal.trace x b t u ∧ Canal.Pulse (run x u) b := by
  obtain ⟨r,f⟩ := Canal.signal a b
  exact ⟨(v.trim (by omega)).trace r,f.copy ((v.move u).trim (by omega))⟩

theorem hold (a : Canal.inspect Canal.sleeps u t z=true)
    (v : West (lay b t z) x (b+↑u+11)) : Canal.Off x b := by
  obtain ⟨r,y,h,q⟩ := Canal.inspected a b
  apply ((v.trim (by omega)).trace r).off
  have m := v.move u
  rw [q] at m
  have s : Canal.Locked (lay b (t+u) y) b (t+u) := by
    rw [Canal.sleeps,decide_eq_true_eq] at h
    refine ⟨Canal.lower _ _ _,y%2^11,h,?_⟩
    intro i hi
    rw [Canal.upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact (s.protect 0 (m.trim (by omega))).forever

end Rule30.ForwardLoom.Beacon
