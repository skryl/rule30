import Rule30.DoubleTapeThreePatch

/-!
The only possible spurious reappearances of a card inside one turn
are at the period-101 offsets. Here we rule them out by the marker
itself. Two slow collisions need an intermediate stride certificate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt ones ones_bit)
set_option Elab.async false

variable {x : Row} {k r : Key} {q : State} {t m v : Nat}

theorem Drive.head (d : Drive x k) : Fits x (-28) 26 (code k) := by
  intro j hj
  rw [d _ (by omega) (by omega),card,if_neg (by omega),show (-28+↑j+28:Int).toNat=j by omega]

private theorem mismatch (h : Fits (frame x t) (-28-↑t) m v) (small : m≤26)
    (bad : ¬∀ i : Fin m, v.testBit i.val=(code r).testBit i.val) : ¬Drive (run x t) r := by
  intro d
  apply bad
  intro i
  have u := h i.val i.isLt
  rw [frame,show (-28:Int)-↑t+↑i.val+↑t= -28+↑i.val by omega] at u
  exact u.symm.trans (d.head _ (by omega))

private def slow (k : Key) :=
  pack (fun i => card k (-129+i)) 127 ||| (1394519 <<< 127)
private def window (k : Key) :=
  (evolve (slow k) 18 &&& ones 127) ||| (35 <<< 127)
private def walk (k : Key) := Rule30.Stride.parse
  (if k=0 then "3333333333133333333333131331133" else "13333333333133333333333333333")
private def out (k : Key) := if k=0 then 87 else 34

set_option maxRecDepth 4000 in
private theorem checked (k r : Key) :
    k≠2 → 127≤Quick.clear (slow k) 149 18 ∧
    Rule30.Stride.elapsed (walk k)=83 ∧
    Rule30.Stride.checkSteps (out k) 7 133 (window k) (walk k)=true ∧
    (¬∀ i : Fin 7, (out k).testBit i.val=(code r).testBit i.val) := by decide +revert +kernel

private theorem exception (d : Drive x k) (h : Mode x 2) (ne : k≠2) :
    ¬Drive (run x 101) r := by
  obtain ⟨wide,eq,c,bad⟩ := checked k r ne
  have a : Fits x (-129) 127 (pack (fun i => card k (-129+i)) 127) := by
    intro j hj
    rw [pack_bit,decide_eq_true hj,Bool.true_and,d _ (by omega) (by omega)]
  have f : Fits x (-129) 149 (slow k) := a.join h.now (pack_lt _ _)
  have low : Fits (frame x 18) (-129) 127 (evolve (slow k) 18 &&& ones 127) := by
    intro j hj
    rw [Nat.testBit_and,ones_bit,decide_eq_true hj,Bool.and_true]
    exact Quick.reveal f 18 j (by omega)
  have g : Fits (frame x 18) (-129) 133 (window k) := low.join h.later
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : ones 127<2^127))
  have u := Rule30.Stride.sound (r:=frame x 18) (i:=-129)
    (fun j hj => (g j hj).symm) c
  rw [eq] at u
  apply mismatch _ (by decide) bad
  intro i hi
  change frame x (18+83) (-129+↑i)=_
  rw [Ruler.add,frame,show (-129:Int)+↑i+↑(83:Nat)= -129+↑(83:Nat)+↑i by omega]
  exact (u i hi).symm

private def extra : Class := ⟨15,1,18087⟩

set_option maxHeartbeats 2000000 in
private theorem cleared (i : Fin (extra.count*2^8)) :
    7≤Quick.clear (extra.extend i) (extra.width+8) 8 ∧
    LowEq (evolve (extra.extend i) 8) 39 7 := by decide +revert +kernel

theorem overlap_short {a : Int} (h : Fits x a 15 18087) :
    Fits (frame x 8) a 7 39 := by
  have g : Guard extra x a := ⟨0,by decide,h⟩
  obtain ⟨i,u⟩ := g.extend 8
  obtain ⟨l,e⟩ := cleared i
  exact fun _ hi => ((Quick.reveal u 8) _ (by omega)).trans (e.read _ hi)

private def legs (k : Key) (q : State) (t : Nat) := (t-lag k q)/10
private def prior (k : Key) (q : State) (t : Nat) := lag k q+10*legs k q t
private def len (k : Key) (q : State) (t : Nat) :=
  t+start k q-378-9*legs k q t
private def pre (k : Key) (q : State) (t : Nat) :=
  pack (fun i => stock (prior k q t) (-28-↑t+i)) (len k q t) ||| (17 <<< len k q t)

private theorem regular (k : Key) (q : State) (u : Fin 3) :
    let t := 101*(u.val+1)
    let b := len k q t
    let z := pre k q t
    let a := t-prior k q t
    lag k q≤t → prior k q t+a=t ∧
    -406+(start k q:Int)-9*legs k q t= -28-↑t+↑b ∧
    ((a=8 ∧ b=10 ∧ z=18087) ∨
      (11≤Quick.clear z (b+5) a ∧ LowEq (evolve z a) 871 11)) := by
  decide +revert +kernel

private theorem gathered (d : Drive x k) (h : Mode x q) (u : Fin 3)
    (et : t=101*(u.val+1)) (le : lag k q≤t) :
    ¬Drive (run x t) r := by
  have data := regular k q u
  rw [←et] at data
  obtain ⟨finish,whereAt,cond⟩ := data le
  have a := ((d.first h).1.right (legs k q t)).1
  rw [←Ruler.add,whereAt] at a
  let j : Int := -28-↑t
  let n := len k q t
  let z := pre k q t
  let v := prior k q t
  have y : Fits (frame x v) j (n+5) z := by
    have low : Fits (frame (shield x) v) j n
        (pack (fun i => stock v (j+i)) n) := by
      intro i hi
      rw [pack_bit,decide_eq_true hi,Bool.true_and]
      exact a.early _ (by unfold j n at *;omega)
    have high := low.join a.2.1.1 (pack_lt _ _)
    intro i hi
    rw [shield.high _ _ _ (by unfold j;omega)]
    exact high i hi
  rcases cond with ⟨e,f,g⟩|⟨l,w⟩
  · change t-v=8 at e
    change n=10 at f
    change z=18087 at g
    rw [f,g] at y
    have full := overlap_short y
    rw [←Ruler.add,show v+8=t by unfold v at *;omega] at full
    apply mismatch full (by decide)
    exact (show ∀ a : Key, ¬∀ i : Fin 7, (39:Nat).testBit i.val=(code a).testBit i.val by decide) r
  have full : Fits (frame (frame x v) (t-v)) j 11 871 := by
    intro i hi
    exact (Quick.reveal y (t-v) i (Nat.lt_of_lt_of_le hi l)).trans (w.read i hi)
  rw [←Ruler.add,show v+(t-v)=t from finish] at full
  apply mismatch full (by decide)
  exact (show ∀ a : Key, ¬∀ i : Fin 11, (871:Nat).testBit i.val=(code a).testBit i.val by decide) r

theorem Drive.offset (d : Drive x k) (h : Mode x q) (u : Fin 3) :
    ¬Drive (run x (101*(u.val+1))) r := by
  have cases' (k : Key) (q : State) (u : Fin 3) :
      lag k q≤101*(u.val+1) ∨ (q=2 ∧ k≠2 ∧ 101*(u.val+1)=101) := by decide +revert +kernel
  rcases cases' k q u with e|⟨rfl,ne,f⟩
  · exact gathered d h u rfl e
  rw [f]
  exact exception d h ne

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
