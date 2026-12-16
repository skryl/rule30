import Rule30.MovingReelReedRun

/-!
A variable-length column compiler. Each plan supplies an arbitrary
per-tick constraint on sites 6 through 14, checked simultaneously
with restoration of the nine-cell interface and the western tape.
-/
namespace Rule30.MovingReel.Pulse
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Center.Reverse (word short)
open Center.Masks (pre pre_step)
open Sieve (site cap Ready)
open Gauge (Shield)

def allowed (n west east : Nat) (need : Nat → Nat) : Nat → Nat
  | 0 => Cancel.limit 6
  | k+1 =>
    let t := n-(k+1)
    let b := west.testBit t
    Sieve.demand b (east.testBit t) &&& need t &&& pre 9 b (allowed n west east need k)

structure Plan where
  n : Nat
  west : Nat
  east : Nat
  need : Nat → Nat
  ok : Cancel.limit 6 &&& allowed n west east need n=Cancel.limit 6

def Guard (z : Row) (p : Plan) (t : Nat) :=
  (allowed p.n p.west p.east p.need (p.n-t)).testBit (word z 6 9)=true

private theorem valid (a b : Bool) (v : Fin 512) :
    (Sieve.demand a b).testBit v.val=true → a=true ∨ v.val.testBit 0=b := by
  decide +revert +kernel

variable {z : Row} {p : Plan} {t : Nat}

theorem initial (f : Shield z) (p : Plan) : Guard z p 0 :=
  Cancel.Feedback.andRight p.ok f

theorem Guard.finish (h : Guard z p p.n) : Shield z := by
  rw [Guard,Nat.sub_self,allowed] at h
  exact h

theorem Guard.check (a : Guard z p t) (l : t<p.n) :
    (p.need t).testBit (word z 6 9)=true := by
  rw [Guard,show p.n-t=p.n-(t+1)+1 by omega,allowed,
    show p.n-(p.n-(t+1)+1)=t by omega,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_and,Bool.and_eq_true] at a
  exact a.1.2

theorem Guard.next (a : Guard z p t) (l : t<p.n) (f : z 5=p.west.testBit t) :
    (p.west.testBit t=true ∨ z 6=p.east.testBit t) ∧ Guard (step z) p (t+1) := by
  rw [Guard,show p.n-t=p.n-(t+1)+1 by omega,allowed,
    show p.n-(p.n-(t+1)+1)=t by omega,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_and,Bool.and_eq_true] at a
  have g := valid _ _ ⟨_,short z 6 9⟩ a.1.1
  dsimp only at g
  rw [Center.word_bit z 6 (by decide),Int.natCast_zero,Int.add_zero] at g
  refine ⟨g,pre_step z 5 9 _ ?_⟩
  rw [f];exact a.2

def prev (n : Nat) (c : Bool) (a b : Nat) :=
  (a ||| b) ^^^ (((a >>> 1) % 2^(n-1)) ||| (if c then 2^(n-1) else 0))

def pair (p : Plan) (y : Row) : Nat → Nat × Nat
  | 0 => (p.west,p.east)
  | i+1 =>
    let v := pair p y i
    (prev p.n (y (site i)) v.1 v.2,v.1)

def cell (p : Plan) (y : Row) (i t : Nat) :=
  if t<p.n then (pair p y i).1.testBit t else y (site i)

def send (p : Plan) (y : Row) : Row := fun j=>
  if j<6 then cell p y (5-j).toNat 0 else Gauge.base j

structure Along (z : Row) (p : Plan) (y : Row) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell p y i t
  guard : Guard z p t

variable {i : Nat} {y : Row}

theorem past (i : Nat) (h : t<p.n) :
    cell p y (i+1) t=((cell p y i t || (pair p y i).2.testBit t) ^^ cell p y i (t+1)) := by
  have f : (((pair p y i).1 >>> 1) % 2^(p.n-1) |||
        (if y (site i) then 2^(p.n-1) else 0)).testBit t=cell p y i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,cap,cell,Nat.add_comm 1]
    by_cases l : t+1<p.n
    · rw [if_pos l,decide_eq_true (by omega : t<(p.n-1)),
        decide_eq_false (by omega : ¬(p.n-1)=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<(p.n-1)),
      decide_eq_true (by omega : (p.n-1)=t)];simp
  rw [cell,if_pos h,pair]
  dsimp only
  rw [prev,Nat.testBit_xor,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem Along.next (a : Along z p y t) (h : t<p.n) : Along (step z) p y (t+1) := by
  have m := a.guard.next h (by
    rw [←show site 0=5 by decide,a.left,cell,if_pos h,pair])
  refine ⟨?_,m.2⟩
  intro i
  have g : (cell p y i t || z (site i+1))=
      (cell p y i t || (pair p y i).2.testBit t) := by
    cases i with
    | zero =>
      rw [cell,if_pos h,pair,show site 0+1=6 by decide]
      rcases m.1 with f|f
      · dsimp only;rw [f,Bool.true_or,Bool.true_or]
      rw [f]
    | succ i =>
      rw [show site (i+1)+1=site i by unfold site;omega,a.left,pair]
      dsimp only
      rw [cell,cell,if_pos h,if_pos h,pair]
  rw [step,show site i-1=site (i+1) by unfold site;omega,a.left,a.left,
    localRule,g,past i h]
  exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _

theorem along (f : Ready z (send p y)) (l : t≤p.n) : Along (run z t) p y t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,?_⟩
    · rw [run,f.1 _ (by unfold site;omega),send,if_pos (by unfold site;omega),
        show (5-site i).toNat=i by unfold site;omega]
    exact initial f.2 _
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem trace (f : Ready z (send p y)) (l : t<p.n) :
    run z t 5=(p.west).testBit t := by
  rw [←show site 0=5 by decide,(along f (Nat.le_of_lt l)).left,cell,if_pos l,pair]

theorem sent (f : Ready z (send p y)) : Ready (run z p.n) y := by
  have m := along f (Nat.le_refl _)
  refine ⟨?_,m.guard.finish⟩
  intro j l
  have g := m.left (5-j).toNat
  rw [cell,if_neg (by omega),show site (5-j).toNat=j by unfold site;omega] at g
  exact g

theorem same {q : Plan} {k : Nat} (n : p.n=q.n)
    (w : ∀r,k≤r → r<p.n → p.west.testBit r=q.west.testBit r)
    (e : p.east=q.east) (y : Row) (i : Nat) (l : k≤t) :
    cell p y i t=cell q y i t := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    by_cases h : t<p.n
    · cases i with
      | zero =>
        rw [cell,cell,if_pos h,if_pos (by omega),pair,pair]
        exact w _ l h
      | succ i =>
        rw [past _ h,past _ (by omega),ih i (by omega) l,ih i (by omega) (t:=t+1) (by omega)]
        cases i with
        | zero => rw [pair,pair];dsimp only;rw [e]
        | succ i =>
          have d := ih i (by omega) l
          rw [cell,cell,if_pos h,if_pos (by omega)] at d
          rw [pair,pair];dsimp only;rw [d]
    rw [cell,cell,if_neg h,if_neg (by omega)]

theorem common {q : Plan} {x : Row} {k : Nat} (n : p.n=q.n)
    (w : ∀r,k≤r → r<p.n → p.west.testBit r=q.west.testBit r)
    (e : p.east=q.east) (l : k≤p.n)
    (f : Ready z (send p y)) (g : Ready x (send q y)) :
    Cancel.Feedback.Cascade.Low (run z k) (run x k) := by
  intro j h
  rw [←show site (5-j).toNat=j by unfold site;omega,(along f l).left,
    (along g (by omega)).left]
  exact same n w e _ _ (Nat.le_refl _)

end Rule30.MovingReel.Pulse
