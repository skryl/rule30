import Rule30.WatchHeadBeaconEvent

/-!
The installed finite patch uses the same two backgrounds for
all tables and active words. The nonnegative seed depends only
on the program. In particular it contains no input archive.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadRom (Deck launch background)
open HeadEmitter (Book catalog deck)
open Ruler (frame)

def start (z : Word) (s : Nat) := tip z (period z*s+1)
def stop (z : Word) (d : Deck) (s : Nat) := HeadRom.stop d (16^index z*s)
def patch (z : Word) (d : Deck) (s : Nat) :=
  List.ofFn fun i : Fin (stop z d s-start z s).toNat => live z d s (start z s+↑i.val)

def encoding (p : Book) (f : Word → Word) : Encoding where
  left := Watched.code.right
  right := background
  start := fun u => start (f u) (launch 0 u)
  data := fun u => patch (f u) (deck (catalog p [])) (launch 0 u)

theorem blank (z : Word) (d : Deck) (s : Nat) (i : Int) (a : i<start z s) :
    live z d s i=false :=
  (edge z (HeadEmitter.seed false d) (period z*s+1)).2 i a

theorem high (z : Word) (d : Deck) (s n : Nat) :
    live z d s (stop z d s+↑n)=background.read n := by
  rw [live,upper _ _ _ _ (by unfold stop HeadRom.stop HeadRom.lane;omega),
    period,pace,Nat.mul_assoc]
  exact HeadRom.high d _ n

theorem installed (p : Book) (f : Word → Word) (u : Word) :
    (encoding p f).row u=state (f u) (catalog p []) 0 u := by
  let s := launch 0 u
  let d := deck (catalog p [])
  let z := f u
  funext i
  rw [Encoding.row,state,row]
  dsimp only [encoding]
  change (if i<start z s then Watched.code.right.read (start z s-i-1).toNat else
    let k := (i-start z s).toNat
    if h : k<(patch z d s).length then (patch z d s).get ⟨k,h⟩
    else background.read (k-(patch z d s).length))=live z d s i
  split
  · rename_i a
    rw [blank _ _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start z s+↑(i-start z s).toNat=i by omega]
  rename_i a
  have l : start z s<stop z d s := by unfold start tip stop HeadRom.stop HeadRom.lane;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←high z d s,
    show stop z d s+↑((i-start z s).toNat-(stop z d s-start z s).toNat:Nat)=i by omega]

def bound (z w : Word) := (-(start z (launch 0 w))).toNat

theorem covered (p : Book) (f : Word → Word) (u : Word) :
    Span.covers ((encoding p f).row u) (bound (f u) u) := by
  rw [installed,state,row]
  intro i l
  exact blank _ _ _ _ (by unfold bound at l;omega)

theorem running (p : Book) (f : Word → Word) (u : Word) (s : Nat) :
    frame ((encoding p f).row u) s=
      frame (mount (f u) (HeadEmitter.seed false (deck (catalog p []))))
        (period (f u)*launch 0 u+s+1) := by
  rw [installed,state,row,live,seed,←Ruler.add,
    show period (f u)*launch 0 u+1+s=period (f u)*launch 0 u+s+1 by omega]

/-- Equality of the entire lower half-line at any two times is
impossible for distinct self-delimited inputs or modes. -/
theorem separate {p q : Book} {c b : Bool} {u v : Word} {s t : Nat}
    (h : ∀ j≤0,frame ((encoding p (store c)).row u) s j=
      frame ((encoding q (store b)).row v) t j) : c=b ∧ u=v ∧ s=t := by
  simp only [running] at h
  have e : c=b ∧ u=v ∧
      period (store c u)*launch 0 u+s=period (store b v)*launch 0 v+t :=
    disjoint (x:=HeadEmitter.seed false (deck (catalog p [])))
      (y:=HeadEmitter.seed false (deck (catalog q []))) (fun i a => h i (by unfold limit at a;omega))
  obtain ⟨rfl,rfl,e⟩ := e
  exact ⟨rfl,rfl,by omega⟩

end Rule30.HeadBeacon
