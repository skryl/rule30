import Rule30.TrackSpoolSpindleReelRank

/-!
Static addresses for conditional long words and mandatory zeros.
An entire long word may be present or absent. Every position
filter invariant under translation by P.length therefore has the
same output on these static addresses as on the actual positions.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (printed)
set_option maxHeartbeats 3500000

abbrev Filter := Nat → Bool
def Compatible (K : Filter) (P : Word) := ∀i,K (i+P.length)=K i

def walk (K : Filter) (F : Bool → Word) (i : Nat) : Word → Word
  | [] => []
  | b::bs => (if K i then F b else [])++walk K F (i+1) bs

structure Tag where
  rank : Nat
  cmd : Token

def letters (i : Nat) : Word → List Tag
  | [] => []
  | b::w => ⟨i,some (some b)⟩::letters (i+1) w

def zeros (i : Nat) (pad : Bool) : List Tag :=
  [⟨i,if pad then some none else none⟩,
   ⟨i,if pad then some (some false) else none⟩]

def labels (P : Word) (i : Nat) (pad : Bool) := letters i P++zeros i pad
def report (K : Filter) (F : Bool → Word) (a : Bool) (t : Tag) :=
  if K t.rank then printed F (claim t.cmd (some a)) else []

theorem width (P : Word) (i : Nat) (pad : Bool) : (labels P i pad).length=P.length+2 := by
  have g (Q : Word) (j : Nat) : (letters j Q).length=Q.length := by
    induction Q generalizing j with
    | nil => rfl
    | cons b w ih => rw [letters,List.length_cons,ih,List.length_cons]
  rw [labels,List.length_append,g]
  rfl

theorem split (K : Filter) (F : Bool → Word) (i : Nat) (u v : Word) :
    walk K F i (u++v)=walk K F i u++walk K F (i+u.length) v := by
  induction u generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append,walk,walk,ih,List.append_assoc,List.length_cons,
      show i+1+w.length=i+(w.length+1) by omega]

theorem shift {K : Filter} {P : Word} (h : Compatible K P) (F : Bool → Word)
    (i : Nat) (u : Word) :
    walk K F (i+P.length) u=walk K F i u := by
  induction u generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [walk,walk,h,show i+P.length+1=i+1+P.length by omega,ih]

theorem letterReport (K : Filter) (F : Bool → Word) (i : Nat) (P : Word) (a : Bool) :
    (letters i P).flatMap (report K F a)=if a then walk K F i P else [] := by
  induction P generalizing i with
  | nil => cases a <;> rfl
  | cons b w ih =>
    rw [letters,List.flatMap_cons,ih]
    cases a <;> simp [report,claim,Burst.emit,printed,walk]

theorem zeroReport (K : Filter) (F : Bool → Word) (i : Nat) (pad a : Bool) :
    (zeros i pad).flatMap (report K F a)=if K i && pad then F false else [] := by
  cases a <;> cases pad <;> cases e : K i <;>
    simp [zeros,List.flatMap_cons,report,printed,claim,Burst.emit,e]

theorem segmentReport {K : Filter} {P : Word} (h : Compatible K P) (F : Bool → Word)
    (i : Nat) (pad a : Bool) (w : Word) :
    walk K F i (segment P pad a++w)=
      (labels P i pad).flatMap (report K F a)++walk K F (i+pad.toNat) w := by
  rw [segment,List.append_assoc,split K F i,labels,List.flatMap_append,letterReport,zeroReport,
    List.append_assoc]
  have q (r : Word) : walk K F (i+(if a then P else []).length) r=walk K F i r := by
    cases a
    · rfl
    exact shift h F i r
  rw [q]
  cases a <;> cases pad <;> simp [walk]

def flag (g : Word) (i : Nat) : Bool := g[i]?.getD false
def base (g : Word) : Nat → Nat
  | 0 => 0
  | i+1 => base g i+(flag g i).toNat

def packets (P g : Word) (i : Nat) := labels P (base g i) (flag g i)
def collect (f : Nat → Bool → Word) (i : Nat) : Word → Word
  | [] => []
  | a::w => f i a++collect f (i+1) w

def stub (P g : Word) (K : Filter) (F : Bool → Word) (i : Nat) (a : Bool) :=
  (packets P g i).flatMap (report K F a)

theorem collectAt {K : Filter} {P : Word} (h : Compatible K P) (F : Bool → Word)
    (g u v : Word) (i : Nat) (l : v.length=u.length)
    (b : ∀r,r<v.length → g[i+r]?=v[r]?) :
    collect (stub P g K F) i u=walk K F (base g i) (normalize P v u) := by
  induction u generalizing i v with
  | nil => cases v <;> simp_all [normalize,collect,walk]
  | cons a w ih =>
    cases v with
    | nil => simp at l
    | cons q v =>
      have e : flag g i=q := by
        have d := b 0 (by simp)
        rw [Nat.add_zero] at d
        rw [flag,d]
        rfl
      rw [collect,stub,packets,normalize,segmentReport h,ih v (i+1) (by simpa using l)
        (fun r l => by rw [show i+1+r=i+(r+1) by omega,b _ (by simp;omega)];rfl),base,e]

theorem collected {K : Filter} {P u : Word} {ns : List Nat} (h : Compatible K P)
    (F : Bool → Word) (l : Fits ns u) :
    collect (stub P (guide ns) K F) 0 u=walk K F 0 (u.flatMap (Track.emit P)) := by
  rw [collectAt h F _ _ _ _ l.length (by intro r _;rw [Nat.zero_add]),l.same]
  rfl

end Rule30.TrackSpool.Spindle.Reel.Rank
