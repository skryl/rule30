import Rule30.QuickWaveBit
import Rule30.QuickArray

/-!
Spatially separated flags send their values to one fixed observer.
The first high index is unrestricted. All later flags are irrelevant
to the first report. With no high flag the run is silent forever.
-/
namespace Rule30.Quick.Seven.Scan

def slot (k : Nat) := 1788+1890*k
def date (k : Nat) := 9624+8820*k
def stream (f : Nat → Bool) : Row := fun i =>
  if 1788≤i ∧ (i-1788)%1890=0 then f ((i-1788).toNat/1890) else base 0 i

theorem raw (f : Nat → Bool) (k : Nat) : stream f (slot k)=f k := by
  rw [stream,if_pos (by unfold slot;omega),
    show ((↑(slot k):Int)-1788).toNat/1890=k by unfold slot;omega]

theorem blank (k : Nat) : base 0 (slot k)=false := by
  rw [show slot k=location (126*k) by unfold slot location;omega,raw_low]

private theorem bare {f : Nat → Bool} (i : Int) (a : ∀ k, i=↑(slot k) → f k=false) :
    stream f i=base 0 i := by
  rw [stream]
  split
  · have e : i=↑(slot ((i-1788).toNat/1890)) := by unfold slot;omega
    rw [a _ e]
    exact (congrArg (base 0) e |>.trans (blank _)).symm
  rfl

variable {f : Nat → Bool} {k : Nat}

theorem hit (a : Priority.First f k) : First (stream f) (date k) := by
  have p : Loaded (stream f) 118 (126*k) 8 := by
    intro i hi
    rw [←high,wire,show location (126*k)=slot k by unfold slot location;omega]
    split
    · next e => rw [e,raw,a.1]
    apply bare
    intro j ej
    apply a.2
    unfold reach at hi
    unfold slot at *
    omega
  rw [show date k=9624+70*(126*k) by unfold date;omega]
  exact solitary _ p

theorem dark (a : ∀ k, f k=false) : ¬Watched.alarm.eventually (stream f) := by
  have e : stream f=base 0 := funext (fun i => bare i (fun k _ => a k))
  rintro ⟨t,p⟩
  rw [e,advance] at p
  exact quiet t p

theorem reads (f : Nat → Bool) (t : Nat) :
    First (stream f) t ↔ ∃ k, Priority.First f k ∧ t=date k := by
  constructor
  · intro u
    rcases Priority.alternatives f with a|⟨k,a⟩
    · exact False.elim (dark a ⟨_,u.1⟩)
    refine ⟨k,a,?_⟩
    have v := hit a
    have l : ¬ t<date k := fun h => v.2 _ h u.1
    have r : ¬ date k<t := fun h => u.2 _ h v.1
    omega
  rintro ⟨j,p,rfl⟩
  exact hit p

def code : Encoding where
  left := ⟨List.ofFn (fun i : Fin 15 => base 0 (-↑i.val-1)),by simp⟩
  right := ⟨List.ofFn (fun i : Fin 15 => base 0 i.val),by simp⟩
  start _ := 0
  data l := List.ofFn fun i : Fin (1890*l.length) => stream (Priority.flags l) i.val

theorem encoded (l : List Bool) : code.row l=stream (Priority.flags l) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<0
  · rw [if_pos (show i<code.start l from lo),bare _ (by intro j;unfold slot;omega)]
    simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn,base]
    congr 2
    omega
  rw [if_neg (show ¬i<code.start l from lo)]
  change (if h : (i-0).toNat<(code.data l).length then (code.data l).get ⟨_,h⟩
    else code.right.read ((i-0).toNat-(code.data l).length))=_
  have len : (code.data l).length=1890*l.length := by simp only [code,List.length_ofFn]
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn,show (↑(i-0).toNat:Int)=i by omega]
  rename_i u
  rw [len] at u
  rw [len,bare _ (by
    intro j ej
    have v : l.length≤j := by unfold slot at ej;omega
    rw [Priority.flags,List.getElem?_eq_none v];rfl)]
  simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn,base]
  congr 2
  omega

theorem reports (l : List Bool) :
    Watched.alarm.eventually (code.row l) ↔ ∃ k : Nat, l[k]?=some true := by
  rw [encoded]
  rcases Priority.alternatives (Priority.flags l) with a|⟨k,a⟩
  · apply iff_of_false (dark a)
    rintro ⟨i,e⟩
    have p := a i
    rw [Priority.flags,e] at p
    contradiction
  refine iff_of_true ⟨_,(hit a).1⟩ ⟨k,?_⟩
  have e := a.1
  unfold Priority.flags at e
  cases v : l[k]? <;> simp_all

end Rule30.Quick.Seven.Scan
