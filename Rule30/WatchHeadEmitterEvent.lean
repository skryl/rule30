import Rule30.WatchHeadEmitterFetch

/-!
At command entry, the raw mode bit determines the carry geometry.
On the first coincidence the next-tick physical selector chooses a
table. Both of its local branch gates have fired before the first
clearance. The observer still compares bands and counts returns.
-/
namespace Rule30.HeadEmitter
open HeadRom (Deck End load span table)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound)
open Ruler (frame)

def firstAt (x : Row) (u : Nat) :=
  ready (frame x u) && (List.range u).all (fun i => !ready (frame x i))

def eventAt (x : Row) (t : Nat) :=
  let c := !x (-1)
  someUpTo t fun j => someUpTo t fun a =>
    popAt c x j a && someUpTo (32*a) fun u =>
      firstAt x u && someUpTo t fun n =>
        let y := readout (frame x u)
        HeadRom.endAt y n && writeAt c (after x a) (load y n) (t-a)

def elapsed (c : Bool) (p : Catalog) (j : Nat) (b : Bool) (w : Word) :=
  HeadRom.cost j b w+HeadRom.duration (j+1) w (output c p j (b::w))

theorem firstTest (x : Row) (u : Nat) : firstAt x u=true ↔ First x u := by
  simp [firstAt,First,List.all_eq_true]

theorem checked (x : Row) (t : Nat) : eventAt x t=true ↔
    ∃ j,j≤t ∧ ∃ a,a≤t ∧ popAt (!x (-1)) x j a=true ∧ ∃ u,u≤32*a ∧ First x u ∧
      ∃ n,n≤t ∧ End (readout (frame x u)) n ∧
        writeAt (!x (-1)) (after x a) (load (readout (frame x u)) n) (t-a)=true := by
  simp only [eventAt,anyBound,Bool.and_eq_true,firstTest,HeadRom.checkedEnd]

theorem entered (c : Bool) (p : Catalog) (j : Nat) (w : Word) :
    (!state c p j w (-1))=c := mode c (deck p) (HeadRom.launch j w)

theorem trigger (c : Bool) (p : Catalog) (j : Nat) (b : Bool) (w : Word)
    {u : Nat} (h : First (state c p j (b::w)) u) : u+2<32*HeadRom.cost j b w := by
  have g := (HeadRom.delay j b w).1
  rw [(arrival ..).mp h,wait]
  split <;> omega

theorem progress (c : Bool) (p : Catalog) (j : Nat) (w : Word) {t : Nat}
    (h : eventAt (state c p j w) t=true) : 0<t ∧ w≠[] := by
  rw [checked,entered] at h
  obtain ⟨_,_,a,l,e,_⟩ := h
  rw [state,row,pop] at e
  have f : HeadRom.row (deck p) j w 12=false := e.1
  rw [HeadRom.empty] at f
  exact ⟨Nat.lt_of_lt_of_le e.2.2.1 l,by simpa using f⟩

theorem unique (c : Bool) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (t : Nat) :
    eventAt (state c p j (b::w)) t=true ↔ t=elapsed c p j b w := by
  rw [checked,entered]
  constructor
  · rintro ⟨i,_,a,l,e,u,_,h,n,_,z,g⟩
    rw [state,row,pop] at e
    obtain ⟨rfl,rfl⟩ := HeadRom.samePop (HeadRom.pop (deck p) j b w) e
    obtain ⟨k,y⟩ := issued c p j (b::w) h
    obtain rfl := HeadRom.lengthUnique z k
    rw [y] at g
    change writeAt c (after (row c (deck p) j (b::w)) _) _ _=true at g
    rw [afterPop,writing] at g
    rw [elapsed];omega
  rintro rfl
  have l := (HeadRom.delay j b w).1
  have v := HeadRom.sizeBound (j+1) w (output c p j (b::w))
  let u := wait (signal p j (b::w))
  have h : First (state c p j (b::w)) u := (arrival ..).mpr rfl
  have z := trigger c p j b w h
  obtain ⟨a,r⟩ := issued c p j (b::w) h
  rw [elapsed]
  refine ⟨j,by omega,HeadRom.cost j b w,by omega,?_,u,by omega,h,
    span (output c p j (b::w)),by omega,a,?_⟩
  · rw [state,row,pop]
    exact HeadRom.pop (deck p) j b w
  rw [r,Nat.add_sub_cancel_left]
  change writeAt c (after (row c (deck p) j (b::w)) _) _ _=true
  rw [afterPop,writing]

theorem plus (x : Row) (a b : Nat) : after x (a+b)=after (after x a) b := by
  rw [after,Nat.mul_add,Ruler.add];rfl

theorem transition (c : Bool) (p : Catalog) (j : Nat) (b : Bool) (w : Word) :
    after (state c p j (b::w)) (elapsed c p j b w)=
      state c p (j+1) (w++output c p j (b::w)) := by
  rw [state,elapsed,plus,afterPop,write,state]

end Rule30.HeadEmitter
