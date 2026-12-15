import Rule30.QuickLibraryPaceScan
import Rule30.QuickLibraryBraidCap

/-!
Fixed geometry for a given length and threshold. The scores and
traversal times play no part in this encoder. The western end is a
finite inverse image of an alternating half-line.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet
open Pulse (Left pull)
open Watched.Control (Rail Pair)
open Carrier (Stable alt)

def lanes (n : Nat) := 76*n+10

def start (c : Nat) : Int := 13+60*↑c

def top (n c : Nat) : Int := start c+↑(1264*n+116:Nat)

def bottom (n c : Nat) : Int := start c-48*↑(lanes n)

def capTime (n c : Nat) := (1-bottom n c).toNat

def paint (j : Int) : List Tile → Row
  | [] => fun _ => false
  | u::s => fun i =>
    if j-↑u.width≤i then u.init.testBit (i-(j-↑u.width)).toNat
    else paint (j-↑u.width) s i

def wind (t : Nat) : Nat → Rail
  | 0 => alt
  | i+1 => pull (wind t i) (Cap.rays (t-1-i))

def seed (a : Bool) (s : List Record) (c : Nat) : Row := fun i =>
  let n := s.length
  let j := top n c
  let b := bottom n c
  let T := capTime n c
  if j≤i then if i<j+32 then (launch a).testBit (i-j).toNat else false
  else if start c≤i then paint j (body s) i
  else if b≤i then paint (start c) (track (lanes n)) i
  else wind T T (b-1-i).toNat

variable {x : Row} {j : Int} {n c t : Nat} {s : List Record} {a : Bool}

theorem painted (w : List Tile)
    (h : ∀ i, j-↑(span w)≤i → i<j → x i=paint j w i) : Bed x j 0 w := by
  induction w generalizing j with
  | nil => trivial
  | cons u w ih =>
    rw [Bed,u.init_eq]
    simp only [span] at h
    constructor
    · intro i hi
      rw [h _ (by omega) (by omega)]
      simp only [paint]
      rw [if_pos (by omega),
        show (j-↑u.width+↑i-(j-↑u.width)).toNat=i by omega]
    apply ih
    intro i lo hi
    rw [h _ (by omega) (by omega)]
    simp only [paint]
    rw [if_neg (by omega)]

theorem program (a : Bool) (s : List Record) (c : Nat) :
    Loaded (seed a s c) (top s.length c) a s := by
  constructor
  · intro i hi
    simp only [seed]
    rw [if_pos (by omega),if_pos (by omega),
      show (top s.length c+↑i-top s.length c).toNat=i by omega]
  apply painted
  intro i lo hi
  rw [body_width] at lo
  simp only [seed]
  rw [if_neg (by omega),if_pos (by unfold top at lo;omega)]

theorem line (a : Bool) (s : List Record) (c : Nat) :
    Bed (seed a s c) (start c) 0 (track (lanes s.length)) := by
  apply painted
  intro i lo hi
  rw [track_width] at lo
  simp only [seed]
  rw [if_neg (by unfold top;omega),if_neg (by omega),if_pos (by unfold bottom;omega)]

theorem blank (a : Bool) (s : List Record) (c : Nat) :
    Closed (seed a s c) (top s.length c) := by
  intro i hi
  simp only [seed]
  rw [if_pos (by omega),if_neg (by omega)]

theorem finish_site (h : c≤n) : bottom n c+↑(capTime n c)=1 := by
  unfold capTime bottom start lanes
  omega

private theorem pairs_eq (p : Rail) (q : Pair) (i : Nat) :
    Watched.Control.pairs p q i=Decade.pairs p q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Watched.Control.pairs,Decade.pairs,ih];rfl

private theorem steady {p : Rail} (h : Stable p n) (q : Pair) :
    Stable (pull p q) (n+5) := by
  intro j
  rw [pull,pairs_eq,show j+(n+5)+1=j+(n+6) by omega]
  exact h.pulled q j

theorem fixed (t i : Nat) : Stable (wind t i) (5*i) := by
  induction i with
  | zero => intro j;rfl
  | succ i ih =>
    rw [wind,show 5*(i+1)=5*i+5 by omega]
    exact steady ih _

theorem western (a : Bool) (s : List Record) (c i : Nat) :
    let T := capTime s.length c
    seed a s c (bottom s.length c-1-↑(i+5*T:Nat))=alt i := by
  simp only [seed]
  rw [if_neg (by unfold bottom top;omega),if_neg (by unfold bottom;omega),
      if_neg (by omega),show (bottom s.length c-1-
        (bottom s.length c-1-↑(i+5*capTime s.length c:Nat))).toNat=
      i+5*capTime s.length c by omega]
  exact fixed _ _ _

theorem west_clock (g : Guard (seed a s c) (bottom s.length c) 0 (capTime s.length c))
    (le : t≤capTime s.length c) :
    Left (run (seed a s c) t) (bottom s.length c+↑t)
      (wind (capTime s.length c) (capTime s.length c-t)) := by
  induction t with
  | zero =>
    intro i
    simp only [run,seed,Nat.sub_zero,Int.natCast_zero,Int.add_zero]
    rw [if_neg (by unfold bottom top;omega),if_neg (by unfold bottom;omega),if_neg (by omega),
        show (bottom s.length c-1-(bottom s.length c-1-↑i)).toNat=i by omega]
  | succ t ih =>
    have h := ih (by omega)
    rw [show capTime s.length c-t=capTime s.length c-(t+1)+1 by omega,wind,
        show capTime s.length c-1-(capTime s.length c-(t+1))=t by omega] at h
    have e := g t (by omega)
    rw [Nat.zero_add] at e
    rw [run,show bottom s.length c+↑(t+1:Nat)=bottom s.length c+↑t+1 by omega]
    apply h.next
    exact Prod.ext (by simpa [Cap.rays] using (e 0 (by decide)).symm)
      (e 1 (by decide)).symm

theorem held (h : Left x 1 alt) (t : Nat) (i : Int) (le : i≤0) :
    run x t i=decide (i%2=0) := by
  induction t generalizing i with
  | zero =>
    have a := h (-i).toNat
    rw [alt,show (1:Int)-1-↑(-i).toNat=i by omega] at a
    exact a.trans (decide_eq_decide.mpr (by omega))
  | succ t ih =>
    rw [run,step,ih (i-1) (by omega),ih i le]
    by_cases a : i%2=0
    · simp [localRule,a,show (i-1)%2≠0 by omega]
    rw [ih (i+1) (by omega)]
    simp [localRule,a,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega]

end Rule30.Quick.Seven.Library.Braid.Pace
