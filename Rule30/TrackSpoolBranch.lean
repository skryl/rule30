import Rule30.TrackSpoolHold

/-! The persistent readout uses a different, data-independent wiring of
the same runs. Old and new slots alternate in source order. Child 2i
reuses its parent's slot, and 2i+1 uses a distinct slot in the next
bank. The observation map performs this permutation. -/
namespace Rule30.TrackSpool.Branch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open RingScan
set_option Elab.async false

def slot : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,i => slot k (i/2) + (i%2)*2^k
def site (s p : Nat) := 60*s+p

def x : List Nat := [24,9,10,11,15,16,17,21,22,6,23,27,28,29,33,34]
def first : List Nat := [31,32,36,33,34,35,37,38,39,40,41,43]
def live : List Nat := [22,23,24,25,26,27,28,29,3,4,5,6,7,8,9,10]
def last : List Nat := [11,13,14,15]
def a := first ++ live
def b := live ++ last

def bank (u : Tape) (s : Nat) (m : List Nat) := m.map fun p => u (site s p)
def wire (k : Nat) (y : Bool) (u : Tape) (i : Nat) :=
  let s := slot k i
  if y then bank u s a ++ bank u (s+2^k) b else bank u s x
def image (k : Nat) (y : Bool) : CTS.Config (Weave.program table) :=
  let u := view (2^k) y
  ⟨Weave.slot (u 0),(List.range (2^k)).flatMap (wire k y u)⟩

variable {k i j p q s t : Nat}

theorem slots (k i : Nat) : slot k i<2^k := by
  induction k generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [slot,Nat.pow_succ]
    have a := ih (i/2)
    rcases show i%2=0 ∨ i%2=1 by omega with h|h <;> rw [h] <;> simp <;> omega

theorem distinct (hi : i<2^k) (hj : j<2^k) (e : slot k i=slot k j) : i=j := by
  induction k generalizing i j with
  | zero => rw [Nat.pow_zero] at hi hj;omega
  | succ k ih =>
    rw [slot,slot] at e
    rw [Nat.pow_succ] at hi hj
    have a := slots k (i/2)
    have b := slots k (j/2)
    have g := ih (i:=i/2) (j:=j/2) (by omega) (by omega)
    rcases show i%2=0 ∨ i%2=1 by omega with h|h <;>
      rcases show j%2=0 ∨ j%2=1 by omega with f|f <;>
      rw [h,f] at e <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e <;> omega

theorem children (k i : Nat) :
    slot (k+1) (2*i)=slot k i ∧ slot (k+1) (2*i+1)=slot k i+2^k := by
  rw [slot,slot]
  simp [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]

theorem separated (hp : p<60) (hq : q<60) :
    site s p=site t q ↔ s=t ∧ p=q := by unfold site;omega

def Legal (m : List Nat) := m.Nodup ∧ ∀ p∈m,0<p ∧ p<60

theorem layout :
    Legal x ∧ Legal a ∧ Legal b ∧
    x.map X=block false ∧ a.map Y ++ b.map Y=block true := by
  unfold Legal
  decide +kernel

theorem capture (m : List Nat) (h : Legal m) (k : Nat) (l : s<2*2^k) (y : Bool) :
    bank (view (2^k) y) s m=m.map (rays y) := by
  apply List.map_congr_left
  intro p hp
  have z := (h.2 p hp).2
  rw [measured (Nat.two_pow_pos k) y (show site s p<start (2^k) by unfold site start;omega)]
  cases y <;> simp [rays,X,Y,site,show (60*s+p)%6=p%6 by omega]

theorem literal (k i : Nat) (y : Bool) :
    wire k y (view (2^k) y) i=block y := by
  have s := slots k i
  obtain ⟨h,g,j,u,v⟩ := layout
  cases y
  · change bank _ _ _=_
    rw [capture x h _ (by omega)]
    exact u
  change bank _ _ _ ++ bank _ _ _=_
  rw [capture a g _ (by omega),capture b j _ (by omega)]
  exact v

theorem configuration (k : Nat) (y : Bool) :
    image k y=Code.epoch source (2*k+y.toNat) := by
  have a := Nat.two_pow_pos k
  rw [image,generation]
  rw [project _ _ y (fun i _ => literal k i y),
    high a (show 0%6=0 from rfl) (show 0<start (2^k) by unfold start;omega)]

theorem relay (k i : Nat) (p : Nat) (d : Bool) (hp : p=24 ∨ p=6) :
    let v := site (slot k i) 6
    let r := site (slot (k+1) (2*i+d.toNat)) p
    view (2^k) false v=true ∧ view (2^k) true r=true ∧
      cut (2^k) v r=false ∧ view (2^(k+1)) false r=true ∧
      atTime (replace (view (2^k) true) r false) 1 r=false := by
  have f : slot k i≤slot (k+1) (2*i+d.toNat) := by
    cases d
    · rw [Bool.toNat_false,Nat.add_zero (2*i),(children k i).1];exact Nat.le_refl _
    rw [Bool.toNat_true,(children k i).2];exact Nat.le_add_right _ _
  have a := slots (k+1) (2*i+d.toNat)
  rw [Nat.pow_succ] at a
  let r := site (slot (k+1) (2*i+d.toNat)) p
  have h : r%6=0 := by unfold r site;omega
  have l : r<start (2^k) := by unfold r site start;omega
  have z := drives (p:=site (slot k i) 6) (by unfold site;omega) h (by unfold r site;omega) l

  have e : replace (view (2^k) true) r false=changed (2^k) (fun j => decide (j≠r)) := by
    funext j
    rw [replace,changed,write]
    by_cases w : j=r
    · simp [w,h]
    simp [w]
  dsimp only
  refine ⟨z.1,z.2.1,z.2.2,high (Nat.two_pow_pos (k+1)) h (by rw [Nat.pow_succ];unfold start at *;omega) false,?_⟩
  rw [e,run_eq,steps,steps,transfer _ (by unfold start at *;omega),h]
  simp [r]

theorem lineage (k i m : Nat) :
    slot (k+m) (i*2^m)=slot k i := by
  induction m with
  | zero => rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2,←Nat.add_assoc,(children _ _).1,ih]

theorem persistent (k i p m : Nat) (keep : Tape) (hi : i<2^(k+1)) (h : p=24 ∨ p=6) :
    let r := site (slot (k+1) i) p
    let later := site (slot (k+1+m) (i*2^m)) p
    i*2^m<2^(k+1+m) ∧ r=later ∧
    atTime (changed (2^k) keep) (xDate (2^(k+1+m))-yDate (2^k)) later=keep r ∧
    atTime (changed (2^k) keep) (yDate (2^(k+1+m))-yDate (2^k)) later=keep r := by
  dsimp only
  rw [lineage]
  have a := slots (k+1) i
  rw [Nat.pow_succ] at a
  have d : site (slot (k+1) i) p<start (2^k*2) := by unfold site start;omega
  have u : site (slot (k+1) i) p%6=0 := by unfold site;omega
  refine ⟨by rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _),rfl,?_,?_⟩
  · rw [show k+1+m=k+m+1 by omega,Nat.pow_succ]
    exact (choices keep (Nat.pow_le_pow_right (by decide) (by omega)) d u).2
  exact (choices keep (Nat.pow_le_pow_right (by decide) (by omega)) d u).1

end Rule30.TrackSpool.Branch
