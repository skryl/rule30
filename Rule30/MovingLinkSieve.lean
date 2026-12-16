import Rule30.MovingLinkDrift

/-! A proof of exclusion is a finite table of smaller already proved
exclusions. Guard conflicts require no child. All four unknown eastern
pairs are checked, including the preimages they determine in a retreat. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Flare.Coast (trimmed)
open Watched.Control.Motion.Vault.Ray (hop)

structure Entry where
  slot : Nat
  width : Nat
  before : Nat
  after : Nat
  data : Nat

def Entry.valid (r : Entry) (p : Nat) := Bad p r.slot r.width r.before r.after r.data

def Entry.fits (r : Entry) (i w u v z : Nat) :=
  r.slot==i && r.width.ble w && r.before.ble u &&
    r.after.ble v && z%2^r.width==r.data

theorem Entry.apply {p i w u v z : Nat} {r : Entry}
    (h : r.valid p) (e : r.fits i w u v z=true) : Bad p i w u v z := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at e
  intro x d S A B t a l y g c
  apply h x d S A B t a (by omega) (by omega) (by omega)
  rw [←trimmed _ _ e.1.1.1.2,c,e.2]

/-- Each row starts with a 6-bit time class, 6-bit width, 9 and
8 bits for the margins, then 54 bits of data. The next 2 bits select
the rule. The following four 15-bit fields refer to earlier rows. -/
def unpack (q : Nat) : Entry :=
  ⟨q%64,(q>>>6)%64,(q>>>12)%512,(q>>>21)%256,(q>>>29)%2^54⟩

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal (bit bits)

def atCell (p i r : Nat) :=
  (bits >>> ((p+crest i+533-(41*i+r)%533)%533))%2

theorem cell_eq (p i r : Nat) : atCell p i r=(bit (place p i-↑r)).toNat := by
  rw [atCell,bit,Nat.toNat_testBit,Nat.shiftRight_eq_div_pow]
  suffices q : (p+crest i+533-(41*i+r)%533)%533=((place p i-↑r)%533).toNat by rw [q]
  unfold place
  omega

def west (p i : Nat) := atCell p i 1 + 2*atCell p i 0
def east (p i : Nat) := atCell p i 41 + 2*gap i*atCell p i 40
def both (f : Nat → Bool) := f 0 && f 1
def four (f : Nat → Bool) := (f 0 && f 1) && (f 2 && f 3)

def child (q b : Nat) := (q>>>(85+15*b))%32768
/-- The retreat witnesses are four 58-bit putative preimages.
No uniqueness or correctness is assumed of the supplied words. -/
def old (q b : Nat) := (q>>>(58*b))%2^58
def jump (p i w z b : Nat) :=
  hop (west p i + 4*(z+2^w*b)) % 2^(w+2)

def link (bank : Nat → Nat) (k b i w u v z : Nat) :=
  let j := child (bank k) b
  (j+1).ble k && (unpack (bank j)).fits i w u v z

def checked (p : Nat) (bank back : Nat → Nat) (k : Nat) : Bool :=
  let a := bank k
  let q := unpack a
  match (a>>>83)%4 with
  | 0 => both fun b => link bank k b q.slot (q.width+1)
      q.before q.after (q.data+2^q.width*b)
  | 1 => Nat.ble 1 q.after && four fun b =>
      let y := jump p q.slot q.width q.data b
      y%2^(length q.slot)!=east p q.slot ||
        link bank k b (later q.slot) (q.width+2-length q.slot) (q.before+1)
          (q.after-1) (y >>> length q.slot)
  | _ =>
      let i := earlier q.slot
      let n := length i+q.width
      Nat.ble 1 q.before && four fun b =>
        let x := old (back k) b
        (x >>> n)==b && (hop x%2^n)==(east p i + 2^(length i)*q.data) &&
        (x%4!=west p i || link bank k b i n (q.before-1) (q.after+1) (x/4))

private theorem pair {f : Nat → Bool} (h : both f=true) (b : Fin 2) : f b.val=true := by
  rw [both,Bool.and_eq_true] at h
  rcases (show b.val=0 ∨ b.val=1 by omega) with e|e
  · rw [e];exact h.1
  rw [e];exact h.2

private theorem quad {f : Nat → Bool} (h : four f=true) (b : Fin 4) : f b.val=true := by
  simp only [four,Bool.and_eq_true] at h
  rcases (show b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 by omega) with e|e|e|e
  · rw [e];exact h.1.1
  · rw [e];exact h.1.2
  · rw [e];exact h.2.1
  rw [e];exact h.2.2

private theorem west_eq (p i : Nat) : west p i=low p i := by
  simp only [west,low,cell_eq,Int.natCast_one,Int.natCast_zero,Int.sub_zero]

private theorem east_eq (p i : Nat) : east p i=high p i := by
  rw [east,high,cell_eq,cell_eq]
  rfl

private theorem jump_eq (p i w z b : Nat) :
    jump p i w z b=forward p i w z b := by rw [jump,forward,west_eq]

theorem sound {p k : Nat} {bank back : Nat → Nat}
    (h : checked p bank back k=true)
    (a : ∀ j<k, (unpack (bank j)).valid p) :
    (unpack (bank k)).valid p := by
  have use {b i w u v z : Nat} (e : link bank k b i w u v z=true) :
      Bad p i w u v z := by
    dsimp only [link] at e
    rw [Bool.and_eq_true,Nat.ble_eq] at e
    exact Entry.apply (a _ e.1) e.2
  dsimp only [checked] at h
  unfold Entry.valid
  split at h
  · exact split fun b => use (pair h b)
  · rw [Bool.and_eq_true,Nat.ble_eq] at h
    apply next h.1
    intro b y
    have e := quad h.2 b
    simp only [Bool.or_eq_true,bne_iff_ne,jump_eq,east_eq] at e
    exact use (e.resolve_left fun r => r y)
  rw [Bool.and_eq_true,Nat.ble_eq] at h
  apply prev h.1 (fun b => old (back k) b.val)
  intro b
  have e := quad h.2 b
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,east_eq,west_eq] at e
  exact ⟨e.1.1,e.1.2,fun y => use (e.2.resolve_left fun r => r y)⟩

def verified (p : Nat) (bank back : Nat → Nat) (offset : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checked p bank back (offset+n) && verified p bank back offset n

def Good (p : Nat) (bank : Nat → Nat) (m : Nat) :=
  ∀ j<m, (unpack (bank j)).valid p

theorem Good.extend {p offset n : Nat} {bank back : Nat → Nat} (g : Good p bank offset)
    (h : verified p bank back offset n=true) : Good p bank (offset+n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [verified,Bool.and_eq_true] at h
    intro j l
    by_cases r : j=offset+n
    · rw [r];exact sound h.1 (ih h.2)
    exact ih h.2 _ (by omega)

theorem empty (p : Nat) (bank : Nat → Nat) : Good p bank 0 := by
  intro j l
  omega

theorem Good.exclude {p n : Nat} {bank : Nat → Nat} (g : Good p bank (n+1))
    (h : (unpack (bank n)).fits 0 1 263 128 (!bit (↑p+1)).toNat=true) :
    Excluded p := Entry.apply (g n (by omega)) h

end Rule30.MovingLink.Angle
