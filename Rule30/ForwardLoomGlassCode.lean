import Rule30.ForwardLoomGlassSeal

/-! Each finite installation has a literal Queue table and a fixed
finite region independent of the input. Every such installation is
a truncation of the same infinite one. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock raw)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)

variable (p : Program) (f : Rule) (n : Nat) (w : Word)

def root : Deck (Focus.orderOf (raw p)) :=
  ⟨Focus.Path.seed p,Focus.power (raw p)⟩

def panel := (root p).stack f (n+1)
def clock := (panel p f n).finite n (launch 0 w)
def infinite := Focus.age ((root p).full f).c (launch 0 w)

theorem loaded : (clock p f n w).Loaded p := by
  have h := (root p).header f (n+1)
  have g : (panel p f n).c.Loaded p :=
    (h.table (Int.le_refl _) _).trans (Focus.literal p)
  have b := (panel p f n).lower n (launch 0 w)
  exact (b.table ((panel p f n).height n) _).trans (Focus.agedLoaded _ _ g)

theorem fullLoaded : (infinite p f w).Loaded p :=
  Focus.agedLoaded _ _ (((root p).same f).table (Int.le_refl _) _ |>.trans (Focus.literal p))

theorem installed {i : Nat} (l : i≤n) : Local f (clock p f n w) i :=
  (panel p f n).has n (launch 0 w) l ((root p).all f (n+1) i (by omega))

theorem unlimited (i : Nat) : Local f (infinite p f w) i :=
  ((root p).every f i).localAt _

def left := (panel p f n).edge n
def right : Int := ↑(raw p).length+2
def width := (right p-left p f n).toNat

theorem coincide : Covers (clock p f n w) (infinite p f w) (left p f n) := by
  let q := panel p f n
  have b : Covers ((root p).full f).c q.c (q.edge n) := (root p).frozen f n
  refine ⟨b.d.symm,b.P.symm,rfl,?_⟩
  intro z h
  exact (q.upper n _ _ h).trans (b.row _ _ h).symm

theorem last (i : Int) (h : right p≤i) : (clock p f n w).x i=false := by
  let q := panel p f n
  have g : Covers q.c (root p).c (root p).c.d := (root p).header f (n+1)
  have b : Focus.origin (root p).c (right p) := Focus.room (raw p)
  have l := b.1
  have r := q.height n
  rw [g.d] at r
  exact (q.upper n _ _ (by omega)).trans
    ((g.row _ _ (by omega)).trans (Focus.blank _ _ b _ i h))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := left p f n
  data v := List.ofFn fun i : Fin (width p f n) =>
    (clock p f n v).x (left p f n+↑i.val)

theorem encoded : (code p f n).row w=(clock p f n w).x := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have b : Base (clock p f n w).x (left p f n) 47 := (panel p f n).wall n (launch 0 w)
    rw [b i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left p f n+↑(i-left p f n).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,width] at h
  rw [last p f n w i (by omega)]
  simp [Watched.code,Period.read]

end Rule30.ForwardLoom.Glass
