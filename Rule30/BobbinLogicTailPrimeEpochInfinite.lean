import Rule30.BobbinLogicTailPrimeEpochMemoryRun
import Rule30.BobbinLogicTailPrimeEpochBoard

/-!
One fixed row runs the entire count hierarchy forever. The east half
line is the 20-periodic Q source. On the west a six-periodic field
after a finite prefix clears the entire initial register at tick 7.
Theorem forever is an identity of infinite tapes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector
open Grid.Revisit.Visit
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

variable {x s : Tape} {n k : Nat}

private def start : Tape := fun j => if j<6 then false else (37:Nat).testBit (j%6)

private theorem regular (u : Trace) :
    ∀j≥6+2*u.length, fillTrace u start (j+6)=fillTrace u start j := by
  induction u with
  | nil =>
    intro j l
    rw [List.length_nil] at l
    change start (j+6)=start j
    rw [start,start,if_neg (by omega),if_neg (by omega),show (j+6)%6=j%6 by omega]
  | cons q u ih =>
    intro j l
    rw [List.length_cons] at l
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm] at e
    subst j
    rw [show r+2+6=r+6+2 by omega,fillTrace,fill,fill,push,push,
      show r+6+2=r+2+6 by omega,show r+6+1=r+1+6 by omega,
      ih (r+2) (by omega),ih (r+1) (by omega),ih r (by omega)]

theorem clear : Repeat.unscan lead.reverse empty=start := by
  have chk : ∀j : Fin 26, fillTrace lead.reverse start j.val=false := by decide +kernel
  have e : fillTrace lead.reverse start=empty := by
    funext j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases h : j<26
      · exact chk ⟨j,h⟩
      rw [show j=j-6+6 by omega,regular _ (j-6)
        (by rw [show lead.reverse.length=7 by rfl];omega)]
      exact ih _ (by omega)
  rw [←e,Repeat.unpacked]

def source (s : Tape) := Quad.Pulse.Beat.Toggle.board (Half.load s)
def row := source empty

theorem east (z : Int) (p : 0<z) : row z=Three.wind 4 z :=
  (Quad.Pulse.Beat.Toggle.installed _).1 z p

theorem west (i : Nat) : row (-↑(20+i:Nat))=(37:Nat).testBit (i%6) := by
  rw [row,source,Quad.Pulse.Beat.Toggle.board,if_neg (by omega),
    show (- -↑(20+i:Nat):Int).toNat=20+i by omega,Half.load,Crystal.plate,
    Rec.concat,if_neg (by omega),clear,start,if_neg (by omega),
    show (20+i-14)%6=i%6 by omega]

def stateAt (y : Row) (t : Nat) := drop (Three.western (frame y t)) 14

theorem raw (y : Row) (t i : Nat) :
    stateAt y t i=Rule30.run y t (↑t-↑(14+i:Nat)) := by
  rw [stateAt,drop,Three.western,Ruler.frame]
  congr 1
  omega

/-- A finite source is used only to prove agreement through the chosen
tick. Neither the physical row nor its boundary depends on the tick. -/
private theorem matchAt (s : Tape) (k : Nat) :
    ∃ y n, 2≤n ∧ Running y n (2*k+0) false ∧ drop y n=Half.load s ∧
      ∀t≤24*k, stateAt (source s) t=drop (steps y t) (n+14) := by
  obtain ⟨f,d⟩ := Weighted.prepared [2*k] (fun _ => true) (Half.load s)
  rw [show Weighted.total [2*k] (fun _ => true)=2*k+0 by simp [Weighted.total]] at f
  have q := armed f
  obtain ⟨e,p⟩ := Quad.Pulse.Beat.Toggle.installed (Half.load s)
  refine ⟨_,_,by unfold Weighted.cut;omega,q,d,?_⟩
  intro t l
  rw [stateAt,source,←Quad.Pulse.Beat.Toggle.shadow e q.pulses (d.trans p.symm) (by omega : t≤_),
      Rec.split]

theorem aligned (s : Tape) (k : Nat) : stateAt (source s) (7+24*k)=age k s := by
  obtain ⟨y,n,hn,q,d,v⟩ := matchAt s (k+1)
  obtain ⟨h,p⟩ := Half.run (b:=false) hn q d
  rw [v _ (by omega),steps_add]
  rw [more] at h
  rw [contact h,p]

theorem forever (s : Tape) (k : Nat) : stateAt (source s) (7+(24*k+8))=stored k true s := by
  obtain ⟨y,n,hn,q,d,v⟩ := matchAt s (k+1)
  rw [v _ (by omega)]
  exact (program (b:=false) hn q d).1 k (by omega)

theorem hierarchy (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧ ∀i j,
      Same m (stateAt row (7+24*i)) (stateAt row (7+24*j)) ↔ i%2^(k+4)=j%2^(k+4) := by
  obtain ⟨m,l,g,f⟩ := capacity k
  refine ⟨m,l,g,?_⟩
  intro i j
  rw [row,aligned,aligned]
  have u := f i j true true
  rw [show Same m (stored i true empty) (stored j true empty) ↔ _ from
    retained (s:=empty) (t:=empty) (fun _ _ => rfl) (fun _ _ => rfl) g] at u
  simpa using u

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
