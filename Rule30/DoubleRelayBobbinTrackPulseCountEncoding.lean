import Rule30.DoubleRelayBobbinTrackPulseCountService

/-! A list of independent pairs between a fixed alternating west and
a fixed blank east. The compiler emits 2,240 western cells per sixteen emitted bits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
set_option Elab.async false

open Slot (Pair bits get alt Tail detector)
def parse : List Bool → List Pair
  | _::a::_::b::_::_::_::true::_::_::_::_::_::_::_::_::w => (a,b)::parse w
  | _ => []

theorem inverse (w : List Pair) : parse (input w)=w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    change q::parse (input w)=_
    rw [ih]

def margin (w : List Pair) := 2240*slots w
def west (w : List Pair) := bits (plan (stock w)) (margin w)
def header (w : List Pair) := (west w).reverse ++ [false,true]

def code : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start b := 1-↑(margin (parse b))
  data b := header (parse b)

def row (w : List Pair) := code.row (input w)

theorem westSize (w : List Pair) : (west w).length=margin w := Slot.count _ _

theorem dataSize (w : List Pair) : (code.data (input w)).length=margin w+2 := by
  simp [code,inverse,header,westSize]

theorem middle (w : List Pair) (i : Int) (a : 1-↑(margin w)≤i) (b : i≤2) :
    some (row w i)=(header w)[(i-1+↑(margin w)).toNat]? := by
  rw [row,Encoding.row,show code.start (input w)=1-↑(margin w) by simp [code,inverse],
    if_neg (by omega),dif_pos (by rw [dataSize];omega)]
  have p : (header w).length=margin w+2 := by simp [header,westSize]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [code,inverse,List.get_eq_getElem,show i-(1-↑(margin w))=i-1+↑(margin w) by omega]

theorem east (w : List Pair) (i : Int) (e : 3≤i) : row w i=false := by
  rw [row,Encoding.row,show code.start (input w)=1-↑(margin w) by simp [code,inverse],
    if_neg (by omega),dif_neg (by rw [dataSize];omega)]
  simp [code,Period.read]

theorem outer (w : List Pair) : Tail (row w) (margin w) := by
  intro k l
  rw [row,Encoding.row,show code.start (input w)=1-↑(margin w) by simp [code,inverse],
    if_pos (by omega),Period.read]
  change [true,false].get ⟨(1-↑(margin w)- -↑k-1:Int).toNat%2,_⟩=alt k
  have d : (1-↑(margin w)- -↑k-1:Int).toNat%2=k%2 := by unfold margin at *;omega
  by_cases e : k%2=0
  · simp only [d,e,alt]; rfl
  simp only [d,alt,show k%2=1 by omega]
  rfl

theorem material (w : List Pair) {x : Row} (g : (plan (stock w)).Installed x) :
    Tail x (margin w) := by
  have e (s : Nat) (l : 560*slots w≤s) : (plan (stock w)).clock s=true := by
    cases a : (plan (stock w)).clock s with
    | true => rfl
    | false =>
      obtain ⟨i,q,k,h,v,rfl⟩ := (active (stock w) _).mp a
      have := smallPulse v
      unfold start at l
      rw [finished w i (by omega)] at h
      contradiction
  rw [show margin w=0+4*(560*slots w) by unfold margin;omega]
  apply Slot.rewind
  intro k _
  exact ((Plan.ordinary _ _).actual g _ k).trans (Slot.still e _ _ (Nat.le_refl _))

theorem installed (w : List Pair) : (plan (stock w)).Installed (row w) := by
  constructor
  · intro k
    by_cases l : k<margin w
    · have e := middle w (-↑k) (by omega) (by omega)
      rw [header,List.getElem?_append_left (by rw [List.length_reverse,westSize];omega),
        List.getElem?_reverse (by rw [westSize];omega),westSize,show
          margin w-1-(-↑k-1+↑(margin w):Int).toNat=k by omega,west,get _ _ _ l] at e
      exact Option.some.inj e
    have z := material w (Plan.loaded (plan (stock w)) (fun _ => false)) k (by omega)
    rw [Plan.board,if_pos (by omega),Int.neg_neg,show (↑k:Int).toNat=k by omega] at z
    exact (outer w k (by omega)).trans z.symm
  constructor
  · have e := middle w 1 (by omega) (by omega)
    rw [header,List.getElem?_append_right (by rw [List.length_reverse,westSize];omega),
      List.length_reverse,westSize,show (1-1+↑(margin w):Int).toNat-margin w=0 by omega] at e
    exact Option.some.inj e
  have e := middle w 2 (by omega) (by omega)
  rw [header,List.getElem?_append_right (by rw [List.length_reverse,westSize];omega),
    List.length_reverse,westSize,show (2-1+↑(margin w):Int).toNat-margin w=1 by omega] at e
  exact Option.some.inj e

theorem exactDates (w : List Pair) (t : Nat) :
    detector.fires (run (row w) t) ↔ ∃i,stock w i=some (true,true) ∧ t=start i+95 :=
  raw (installed w) _

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
