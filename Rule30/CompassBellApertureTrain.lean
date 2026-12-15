import Rule30.CompassBellApertureDelay

/-!
Pointwise encoding of an arbitrary finite binary word on a fixed
periodic row. A zero leaves one period untouched, a one raises site
nine in its period. The receiver is the word 101 at sites −2 through
0, inspected every tick. It first fires at 30i+25 for a first one
in slot i, and never fires on an all-zero word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

abbrev Symbols := List Bool

def station : Detector := ⟨-2,[true,false,true],by decide⟩

theorem lit (x : Row) : station.fires x ↔ x (-2)=true ∧ x (-1)=false ∧ x 0=true := by
  constructor
  · intro a
    exact ⟨a ⟨0,by decide⟩,a ⟨1,by decide⟩,a ⟨2,by decide⟩⟩
  rintro ⟨p,q,r⟩ ⟨i,h⟩
  change i<3 at h
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact p
  · exact q
  exact r

theorem implies_heard {x : Row} {t : Nat} (a : station.fires (run x t)) : Heard x t := by
  obtain ⟨l,c,r⟩ := (lit _).mp a
  refine ⟨c,?_⟩
  change localRule (run x t (-2)) (run x t (-1)) (run x t 0)=false
  rw [l,c,r];rfl

def FirstLit (x : Row) (t : Nat) :=
  station.fires (run x t) ∧ ∀ s<t, ¬station.fires (run x s)

theorem Begins.signal {T k : Nat} {w : Tape} (a : Begins T w k) (p : 3≤T) :
    FirstLit (board T w) (T*k+1) := by
  refine ⟨?_,fun s h b => (a.first p).2 _ h (implies_heard b)⟩
  rw [lit,run_add,(a.1.passes p).1]
  have h := aligned T (word T w k)
  refine ⟨?_,h.low p,h.gate.mpr ((hit ..).mpr a.2)⟩
  have e := (h.first p) 1
  change Rule30.step _ (-2)=localRule (lamp T 2) (lamp T 1) false at e
  simpa [lamp,localRule,Nat.mod_eq_of_lt (show 1<T by omega),
    Nat.mod_eq_of_lt (show 2<T by omega)] using e

namespace Train

def tile (b : Bool) : Symbols :=
  List.ofFn fun i : Fin 12 => (if b then 0xe87 else (0xc87:Nat)).testBit i

def west : Period := ⟨List.ofFn (fun i : Fin 12 => wall 3 0 i),by simp⟩
def east : Period := ⟨tile false,by simp [tile]⟩

def stream (u : Symbols) : Tape := fun i =>
  let l := u.flatMap tile
  l[i]?.getD (east.read (i-l.length))

def encode (f : Symbols → Symbols) : Encoding where
  left := west
  right := east
  start _ := 0
  data w := (f w).flatMap tile

theorem west_at (n : Nat) : west.read n=wall 3 0 n := by
  have m : wall 3 0 n=wall 3 0 (n%12) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n<12
      · rw [Nat.mod_eq_of_lt h]
      rw [show n=n-12+12 by omega,Delay.copies,Nat.add_mod_right]
      exact ih _ (by omega)
  rw [m]
  simp only [Period.read,west,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]

theorem installed (f : Symbols → Symbols) (u : Symbols) :
    (encode f).row u=board 3 (stream (f u)) := by
  funext i
  simp only [Encoding.row,encode,board,Int.zero_sub,Int.sub_zero]
  split
  · rw [west_at,show -i-1= -1-i by omega]
  rw [stream]
  dsimp only
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    rfl
  rename_i h
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem lead (b : Bool) (u : Symbols) :
    Matches (stream (b::u)) 12 (if b then 0xe87 else 0xc87) := by
  intro i hi
  simp only [stream,List.flatMap_cons,List.getElem?_append_left
    (by simpa [tile] using hi : i<(tile b).length),
    List.getElem?_eq_getElem (by simpa [tile] using hi : i<(tile b).length),
    Option.getD_some]
  simp only [tile,List.getElem_ofFn]

theorem rest (b : Bool) (u : Symbols) (i : Nat) : stream (b::u) (12+i)=stream u i := by
  simp only [stream,List.flatMap_cons,List.getElem?_append_right
    (by simp [tile] : (tile b).length≤12+i),List.length_append,
    show (tile b).length=12 by simp [tile],Nat.add_sub_cancel_left,
    show 12+i-(12+(u.flatMap tile).length)=i-(u.flatMap tile).length by omega]

/-- Each data bit is present literally in the initial row. -/
theorem raw (u : Symbols) (i : Nat) (hi : i<u.length) : stream u (12*i+9)=u[i] := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b u ih =>
    cases i with
    | zero =>
      rw [lead b u _ (by decide),List.getElem_cons_zero]
      cases b <;> decide
    | succ i =>
      rw [show 12*(i+1)+9=12+(12*i+9) by omega,rest,List.getElem_cons_succ]
      exact ih _ _

theorem neutral (u : Symbols) : stream (false::u)=pad 3 12 (stream u) := by
  funext i
  by_cases h : i<12
  · exact (lead false u i h).trans (Delay.block _ _ h).symm
  rw [show i=12+(i-12) by omega,rest,pad_high]

theorem empty (i : Nat) : stream [] i=(0xc87:Nat).testBit (i%12) := by
  simp only [stream,east,tile,Period.read,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,List.flatMap_nil,List.getElem?_nil,Option.getD_none,
    List.length_nil,Nat.sub_zero,if_neg (by decide : ¬false=true)]

theorem periodic : stream []=pad 3 12 (stream []) := by
  rw [←neutral]
  funext i
  by_cases h : i<12
  · rw [lead false [] _ h,empty,Nat.mod_eq_of_lt h];rfl
  rw [show i=12+(i-12) by omega,rest,empty,empty,Nat.add_mod_left]

theorem idle : ¬∃ t, Heard (board 3 (stream [])) t := by
  rw [correct _ _ (by decide)]
  intro e
  obtain ⟨k,g⟩ := earliest e
  have f := Delay.delayed g
  rw [←periodic] at f
  exact f.1 k (by omega) g.2

theorem first {u : Symbols} {k : Nat} (a : Begins 3 (stream u) k) (d : Nat) :
    Begins 3 (stream (List.replicate d false++u)) (k+10*d) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,neutral,Nat.mul_succ,←Nat.add_assoc]
    exact Delay.delayed ih

theorem signal (i : Nat) (u : Symbols) :
    FirstLit (board 3 (stream (List.replicate i false++true::u))) (30*i+25) := by
  have e : Begins 3 (stream (true::u)) 8 := Delay.raised (lead true u)
  rw [show 30*i+25=3*(8+10*i)+1 by omega]
  exact (first e i).signal (by decide)

theorem unchanged (d : Nat) : stream (List.replicate d false)=stream [] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ,neutral,ih,←periodic]

theorem quiet (d : Nat) : ¬station.eventually (board 3 (stream (List.replicate d false))) := by
  rw [unchanged]
  rintro ⟨t,g⟩
  exact idle ⟨t,implies_heard g⟩

end Train
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
