import Rule30.CompassGrowthCounterRacePairTagNandStep

/-!
One common width per n. The two-bit input changes neither exterior,
length nor starting coordinate. Changing y changes exactly one
initial site. The proof that no site carrying x depends on y uses
the common inverse boundary, including the whole negative tail.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Stop (detector)

def number (w : Tape) := w.length/78-1

def ends (w : Tape) : Bool × Bool :=
  match w.reverse with
  | y::x::_ => (x,y)
  | _ => (false,false)

@[irreducible] def bits (n : Nat) (b : Bool × Bool) :=
  List.ofFn fun i : Fin (width n) => field n b.1 b.2 (beginAt n+↑i.val)

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := beginAt (number w)
  data w := bits (number w) (ends w)

theorem size (r : Nat) (w : Tape) : (pad r w).length=3*r+w.length := by
  induction r with
  | zero => simp [pad]
  | succ r ih => simp [pad,ih];omega

theorem shape (n : Nat) (x y : Bool) :
    number (input n x y)=n ∧ ends (input n x y)=(x,y) := by
  have p (r : Nat) : ∃w,(pad r [x,y]).reverse=y::x::w := by
    induction r with
    | zero => exact ⟨[],rfl⟩
    | succ r ih =>
      obtain ⟨w,e⟩ := ih
      rw [pad,List.reverse_cons,List.reverse_cons,List.reverse_cons,e]
      exact ⟨_,rfl⟩
  constructor
  · rw [number,input,size]
    simp only [List.length_cons,List.length_nil,loops]
    omega
  obtain ⟨w,e⟩ := p (loops n)
  rw [ends,input,e]

theorem uniform (n : Nat) (x y : Bool) :
    (input n x y).length=78*(n+1)+2 ∧
    code.start (input n x y)=beginAt n ∧ (code.data (input n x y)).length=width n := by
  constructor
  · simp only [input,size,loops,List.length_cons,List.length_nil];omega
  simp only [code,(shape n x y).1,bits,List.length_ofFn,and_self]

theorem encoded (n : Nat) (x y : Bool) : code.row (input n x y)=field n x y := by
  funext j
  obtain ⟨a,b⟩ := shape n x y
  rw [Encoding.row]
  dsimp only [code]
  rw [a,b]
  split
  · rename_i h
    rw [Stop.exterior_read,edge _ _ _ _ h,ether]
    apply Queue.Flare.same
    unfold beginAt Cancel.start at *
    omega
  split
  · simp only [bits,List.get_eq_getElem,List.getElem_ofFn]
    rw [show beginAt n+↑(j-beginAt n).toNat=j by omega]
  rename_i h
  simp only [bits,List.length_ofFn,width] at h
  rw [blank _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem split_input (n : Nat) (x y : Bool) (i : Int) :
    let z := code.row (input n x y)
    (i<0 → z i=code.row (input n x false) i) ∧
    (0≤i → z i=code.row (input n true y) i) := by
  rw [encoded,encoded,encoded]
  exact independent n x y i

theorem one_pin (n : Nat) (x : Bool) :
    let lo := code.row (input n x false)
    let hi := code.row (input n x true)
    lo (wire n)=false ∧ hi (wire n)=true ∧ ∀j,j≠wire n → hi j=lo j := by
  rw [encoded,encoded]
  exact eastern n x

theorem one_head (n : Nat) (y : Bool) :
    let lo := run (code.row (input n false y)) (tick n)
    let hi := run (code.row (input n true y)) (tick n)
    lo 8=false ∧ hi 8=true ∧ ∀j,j≠8 → hi j=lo j := by
  rw [encoded,encoded,arrives,arrives]
  dsimp only [pointIn,Growth.replace]
  exact ⟨if_pos rfl,if_pos rfl,fun _ h => (if_neg h).trans (if_neg h).symm⟩

theorem contact (n : Nat) (x y : Bool) :
    let r := run (code.row (input n x y))
    let t := tick n
    r t 8=x ∧ second (r t)=y ∧
    r (t+1) 9=(!x) ∧ r (t+1) 10=(!y) ∧
    r (t+2) 8=x ∧ r (t+2) 9=(!(x && y)) := by
  rw [encoded]
  dsimp only
  rw [run_add _ _ 1,run_add _ _ 2,arrives]
  have g := initial n y
  have a := g.visible x
  have b := g.pins x
  exact ⟨a.1,a.2.1,b.2.2.1,b.2.2.2,(g.nand x).2.2⟩

theorem verdict (n : Nat) (x y : Bool) :
    (detector.eventually (field n x y) ↔ (x && y)=false) ∧
    ((∃t,flash (field n x y) t) ↔ (x && y)=false) := by
  cases x
  · have h := short n y
    exact ⟨iff_of_true ⟨_,(Stop.fires _).mpr h.1.1⟩ rfl,iff_of_true ⟨_,h.2.1⟩ rfl⟩
  cases y
  · have h := delay n
    exact ⟨iff_of_true ⟨_,(Stop.fires _).mpr h.1.1⟩ rfl,iff_of_true ⟨_,h.2.1⟩ rfl⟩
  exact ⟨iff_of_false (busy n).1 (by decide),
    iff_of_false (fun ⟨t,h⟩ => (busy n).2 t h) (by decide)⟩

theorem result (n : Nat) (x y : Bool) :
    let z := code.row (input n x y)
    let c := CTS.initial program (input n x y)
    sim.Rel c z ∧ (Halts CTS.next CTS.halted c ↔ detector.eventually z) ∧
    (Halts CTS.next CTS.halted c ↔ ∃t,flash z t) ∧
    (Halts CTS.next CTS.halted c ↔ (x && y)=false) := by
  rw [encoded]
  have e := (correct n x y).trans (verdict n x y).1
  exact ⟨installed n x y,correct n x y,e.trans (verdict n x y).2.symm,e⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
