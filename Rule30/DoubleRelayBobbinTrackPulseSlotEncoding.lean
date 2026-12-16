import Rule30.DoubleRelayBobbinTrackPulseSlotBuild

/-! A list of independent pairs between a fixed alternating west and
a fixed blank east. The compiler emits 2,000 western cells per record. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

def stock (w : List Pair) : Stock := fun i => w[i]?
def flat (w : List Pair) := w.flatMap fun p => [p.1,p.2]
def parse : List Bool → List Pair
  | a::b::w => (a,b)::parse w
  | _ => []

theorem inverse (w : List Pair) : parse (flat w)=w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    change q::parse (flat w)=_
    rw [ih]

def width (w : List Pair) := 2000*w.length
def west (w : List Pair) := bits (plan (stock w)) (width w)
def patch (w : List Pair) := (west w).reverse ++ [false,true]

def code : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start b := 1-↑(width (parse b))
  data b := patch (parse b)

def row (w : List Pair) := code.row (flat w)

theorem westSize (w : List Pair) : (west w).length=width w := count _ _

theorem size (w : List Pair) : (code.data (flat w)).length=width w+2 := by
  simp [code,inverse,patch,westSize]

theorem middle (w : List Pair) (i : Int) (a : 1-↑(width w)≤i) (b : i≤2) :
    some (row w i)=(patch w)[(i-1+↑(width w)).toNat]? := by
  rw [row,Encoding.row,show code.start (flat w)=1-↑(width w) by simp [code,inverse],
    if_neg (by omega),dif_pos (by rw [size];omega)]
  have p : (patch w).length=width w+2 := by simp [patch,westSize]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [code,inverse,List.get_eq_getElem,show i-(1-↑(width w))=i-1+↑(width w) by omega]

theorem zero (w : List Pair) (i : Int) (e : 3≤i) : row w i=false := by
  rw [row,Encoding.row,show code.start (flat w)=1-↑(width w) by simp [code,inverse],
    if_neg (by omega),dif_neg (by rw [size];omega)]
  simp [code,Period.read]

theorem outer (w : List Pair) : Tail (row w) (width w) := by
  intro k l
  rw [row,Encoding.row,show code.start (flat w)=1-↑(width w) by simp [code,inverse],
    if_pos (by omega),Period.read]
  change [true,false].get ⟨(1-↑(width w)- -↑k-1:Int).toNat%2,_⟩=alt k
  have d : (1-↑(width w)- -↑k-1:Int).toNat%2=k%2 := by unfold width at *;omega
  by_cases e : k%2=0
  · simp only [d,e,alt]; rfl
  simp only [d,alt,show k%2=1 by omega]
  rfl

theorem installed (w : List Pair) : (plan (stock w)).Installed (row w) := by
  constructor
  · intro k
    by_cases l : k<width w
    · have e := middle w (-↑k) (by omega) (by omega)
      rw [patch,List.getElem?_append_left (by rw [List.length_reverse,westSize];omega),
        List.getElem?_reverse (by rw [westSize];omega),westSize,show
          width w-1-(-↑k-1+↑(width w):Int).toNat=k by omega,west,get _ _ _ l] at e
      exact Option.some.inj e
    have z := material (Plan.loaded (plan (stock w)) (fun _ => false))
      (N:=w.length) (fun _ h => List.getElem?_eq_none h) k (by unfold width at l; omega)
    rw [Plan.board,if_pos (by omega),Int.neg_neg,show (↑k:Int).toNat=k by omega] at z
    exact (outer w k (by omega)).trans z.symm
  constructor
  · have e := middle w 1 (by omega) (by omega)
    rw [patch,List.getElem?_append_right (by rw [List.length_reverse,westSize];omega),
      List.length_reverse,westSize,show (1-1+↑(width w):Int).toNat-width w=0 by omega] at e
    exact Option.some.inj e
  have e := middle w 2 (by omega) (by omega)
  rw [patch,List.getElem?_append_right (by rw [List.length_reverse,westSize];omega),
    List.length_reverse,westSize,show (2-1+↑(width w):Int).toNat-width w=1 by omega] at e
  exact Option.some.inj e

theorem exactDates (w : List Pair) (t : Nat) :
    detector.fires (run (row w) t) ↔ ∃i,w[i]?=some (true,true) ∧ t=500*i+496 :=
  raw (installed w) _

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
