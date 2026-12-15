import Rule30.CompassBellApertureSevenSoundPortTideLocal

/-!
A finite contact prefix has the usual periodic exterior. The common
infinite preparation works for every contact and makes no promise
of periodicity on the left. Neither construction uses a run or a hit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare (Base interior)
open Queue.Flare.Focus (age location)
open Pulse (Word)
open ForwardLoom.Glass (Covers)
open CTS (Program)

namespace Deck
variable {i : Nat}
variable {r : Nat} (q : Deck r) (n e : Nat)

def edge := echoTap q.c n-13
def start : Row := fun i =>
  if i<q.edge n then Queue.Flare.bit (47+(i-q.edge n)) else q.c.row e i

theorem wall : Base (q.start n e) (q.edge n) 47 :=
  fun _ h => if_pos h

theorem upper (i : Int) (l : q.edge n≤i) : q.start n e i=q.c.row e i :=
  if_neg (Int.not_lt.mpr l)

theorem height : q.edge n≤q.c.d := by
  have := bound q.c n
  have := down q.c n
  unfold edge
  omega

def finite : Clock where
  x := q.start n e
  d := q.c.d
  P := q.c.P
  E := e
  H := by
    intro j l
    have := q.height n
    rw [Ruler.same (q.upper n e) _ _ (by omega),q.upper n e _ (by omega)]
    exact (age q.c e).H _ l
  B k := (q.c.d-Queue.Flare.inspect (q.edge n) (2^(r+k))).toNat
  L k := by
    have := q.height n
    have := interior (q.edge n) (2^(r+k))
    rw [q.power,←Nat.pow_add,show q.c.d-↑(q.c.d-Queue.Flare.inspect (q.edge n) (2^(r+k))).toNat=
      Queue.Flare.inspect (q.edge n) (2^(r+k)) by omega]
    exact (q.wall n e).changed _

theorem lower : Covers (q.finite n e) (age q.c e) (q.edge n) :=
  ⟨rfl,rfl,rfl,q.upper n e⟩

theorem room (h : i≤n) : q.edge n≤echoTap (age q.c e) i-13 := by
  rw [show echoTap (age q.c e) i=echoTap q.c i from location ..]
  unfold edge
  rcases Nat.lt_or_eq_of_le h with u|u
  · have := gap q.c u
    have := down q.c n
    omega
  rw [u];omega

theorem has (h : i≤n) (k : Ready q.c i) : Local (q.finite n e) i := by
  apply k.localAt (q.lower n e)
  have g := q.room n e h
  rw [show echoTap (age q.c e) i=echoTap q.c i from location ..] at g
  have := down q.c i
  omega

end Deck

variable (p : Program) (n : Nat) (w : Word)

def root : Deck (Queue.Flare.Focus.orderOf (Queue.Fast.raw p)) :=
  ⟨Queue.Flare.Focus.Path.seed p,Queue.Flare.Focus.power (Queue.Fast.raw p)⟩

def prefixDeck := (root p).stack (n+1)
def clock := (prefixDeck p n).finite n (Queue.launch 0 w)
def infinite := Queue.Flare.Focus.age (root p).full.c (Queue.launch 0 w)

private theorem inPlace {r : Nat} (q : Deck r) (a : Covers q.c (root p).c (root p).c.d) :
    (q.finite n (Queue.launch 0 w)).Loaded p := by
  have g : q.c.Loaded p :=
    (a.table (Int.le_refl _) _).trans (Queue.Flare.Focus.literal p)
  exact ((q.lower n (Queue.launch 0 w)).table (q.height n) _).trans
    (Queue.Flare.Focus.agedLoaded _ _ g)

theorem loaded : (clock p n w).Loaded p :=
  inPlace p n w (prefixDeck p n) ((root p).header (n+1))

theorem fullLoaded : (infinite p w).Loaded p :=
  Queue.Flare.Focus.agedLoaded _ _ ((root p).same.table (Int.le_refl _) _ |>.trans (Queue.Flare.Focus.literal p))

theorem installed {i : Nat} (l : i≤n) : Local (clock p n w) i :=
  (prefixDeck p n).has n (Queue.launch 0 w) l ((root p).all (n+1) i (by omega)).1

theorem unlimited (i : Nat) : Local (infinite p w) i :=
  ((root p).every i).1.localAt (e:=Queue.launch 0 w)
    (p:=pivot (root p).full.c i-134) ⟨rfl,rfl,rfl,by intros;rfl⟩ (Int.le_refl _)

def left := (prefixDeck p n).edge n
def right : Int := ↑(Queue.Fast.raw p).length+2
def width := (right p-left p n).toNat

private theorem localCover {r : Nat} (q : Deck r) (b : Covers (root p).full.c q.c (q.edge n)) :
    Covers (q.finite n (Queue.launch 0 w)) (infinite p w) (q.edge n) := by
  refine ⟨b.d.symm,b.P.symm,rfl,?_⟩
  intro z h
  exact (q.upper n _ _ h).trans (b.row _ _ h).symm

theorem coincide : Covers (clock p n w) (infinite p w) (left p n) :=
  localCover p n w (prefixDeck p n) ((root p).frozen n)

theorem last (i : Int) (h : right p≤i) : (clock p n w).x i=false := by
  let q := prefixDeck p n
  have g : Covers q.c (root p).c (root p).c.d := (root p).header (n+1)
  have b : Queue.Flare.Focus.origin (root p).c (right p) := Queue.Flare.Focus.room (Queue.Fast.raw p)
  have l := b.1
  have r := q.height n
  rw [g.d] at r
  exact (q.upper n _ _ (by omega)).trans
    ((g.row _ _ (by omega)).trans (Queue.Flare.Focus.blank _ _ b _ i h))

def code : Encoding where
  left := Queue.Flare.Rounds.left
  right := Watched.code.right
  start _ := left p n
  data v := List.ofFn fun i : Fin (width p n) =>
    (clock p n v).x (left p n+↑i.val)

theorem encoded : (code p n).row w=(clock p n w).x := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have b : Base (clock p n w).x (left p n) 47 := (prefixDeck p n).wall n (Queue.launch 0 w)
    rw [b i h]
    simp only [Queue.Flare.Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left p n+↑(i-left p n).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,width] at h
  rw [last p n w i (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
