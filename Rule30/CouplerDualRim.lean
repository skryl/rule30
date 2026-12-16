import Rule30.CouplerDualWords

/-! A long target on any ordinary pair forces an equally long initial
Flare segment to the west. It is enough to search traces without a
prescribed western background. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

def phase (i : Int) : Tape := fun t =>
  letter (bit (i+39*↑t)) (bit (i+39*↑t+1))

theorem stepWest (i : Int) : pass (phase i)=phase (i-1) := by
  funext t
  rw [pass,phase,phase,phase,show i-1+39*↑t+1=i+39*↑t by omega,
    show i-1+39*↑t=i+39*↑t-1 by omega,show i+39*↑(t+1:Nat)=i+39*↑t+39 by omega,
    ←tick (i+39*↑t)]
  exact (show ∀a b c d, combine (letter b c) (letter (localRule a b c) d)=letter a b
    by decide) _ _ _ _

theorem firstWest : pass target=phase 1 := by
  funext t
  rw [pass,phase,show (1:Int)+39*↑t+1=2+39*↑t by omega,
    show (1:Int)+39*↑t=2+39*↑t-1 by omega,←(rim t).2]
  have h := (rim t).1
  rw [←(rim t).2] at h
  exact (show ∀u v : Digit,∀b, cell (combine u v)=true ∨ cell u=b →
    combine u v=letter (cell (combine u v)) b by decide) _ _ _ h

theorem forced (h : Shows x a n) (l : t+k+1<n) :
    trace x (a-1-↑k) t=phase (1-↑k) t := by
  induction k generalizing t with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,Int.sub_zero,←western,Int.sub_add_cancel,
      ←firstWest,pass,pass,h _ (by omega),h _ (by omega)]
  | succ k ih =>
    rw [show (1:Int)-↑(k+1:Nat)=1-↑k-1 by omega,←stepWest,←western,
      show a-1-↑(k+1:Nat)+1=a-1-↑k by omega,pass,pass,ih (t:=t) (by omega),
      ih (t:=t+1) (by omega)]

theorem fixed (h : Shows x a n) (i : Int) (u : a-↑n<i) (l : i<a) :
    x i=bit (2+(i-a)) := by
  have q := forced h (k:=(a-i-1).toNat) (t:=0) (by omega)
  rw [trace,run,phase,show a-1-↑(a-i-1).toNat=i by omega,
    show 1-↑(a-i-1).toNat+39*↑(0:Nat)=2+(i-a) by omega] at q
  exact (show ∀a b c d,letter a b=letter c d → a=c by decide) _ _ _ _ q

theorem full (h : trace x a=target) : Base x a 2 := by
  intro i l
  exact fixed (a:=a) (n:=(a-i+1).toNat) (fun t _ => congrFun h t) i (by omega) l

def install (x : Row) (a : Int) (n : Nat) : Row := fun i =>
  if i<a then bit (2+(i-a)) else if i≤a+↑n then x i else false

theorem replace (h : Shows x a n) : Shows (install x a n) a n := by
  have q (i : Int) (u : a-↑n<i) (l : i≤a+↑n) : install x a n i=x i := by
    rw [install]
    split
    next r => exact (fixed h i u r).symm
    rfl
  intro t d
  rw [←h _ d,trace,trace]
  congr 1 <;> apply light_cone <;> intro i u l <;> exact q i (by omega) (by omega)

theorem earn (h : Shows x a n) (e : 11*(k+1)≤n) :
    Compact.Survives (run (install x a n) 11) a k :=
  read (fun _ l => if_pos l) (replace h) e

theorem heard (h : trace x a=target) :
    Ready (run x 11) a ∧ ∀j,¬Low (run x 11) a j := by
  have q (k : Nat) := read (full h) (n:=11*(k+1)) (k:=k)
    (fun t _ => congrFun h t) (Nat.le_refl _)
  exact ⟨(q 0).1,fun j => (q (j+1)).2 _ (by omega)⟩

theorem anywhere (a i : Int) : Compact.Forever a ↔ ∃x,trace x i=target := by
  constructor
  · intro g
    obtain ⟨x,u,p⟩ := (limitCriterion i).mpr (preimages g)
    exact ⟨x,complete u p⟩
  rintro ⟨x,h⟩
  obtain ⟨u,p⟩ := heard h
  exact (limitCriterion a).mpr (preimages (a:=i) ⟨_,u,p⟩)

theorem shortTest (a : Int) :
    Compact.Forever a ↔ ∀n,Image target (n+4) (n+1) := by
  constructor
  · intro g n
    obtain ⟨x,h⟩ := (anywhere a a).mp g
    exact ⟨_,by rw [natural,h];exact fun _ _ => rfl⟩
  intro h
  apply (Compact.compact a).mp
  intro k
  obtain ⟨x,e⟩ := (stabilizes target (11*(k+1))).mpr (h _) a
  exact ⟨_,earn e (by omega)⟩

end Rule30.Coupler.Wicket.Dual
