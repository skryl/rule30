import Rule30.ForwardLoomReelKey
import Rule30.ForwardLoomReelRecord

/-! Four literal 34-cell patterns distinguish the two letters,
an end token and the blank. The word itself includes the timing key. -/
namespace Rule30.ForwardLoom.Reel
open HiddenTile

def glyph (a : Record) (i : Nat) :=
  if i=0 then a.flag
  else if i≤26 then (clock a.payload 1).testBit (i-1)
  else signature (i-27)

def alert (a : Record) : Detector :=
  ⟨-26,List.ofFn (fun i : Fin 34 => glyph a i.val),by simp⟩

theorem glyph_iff (x : Row) (a : Record) :
    (alert a).fires x ↔ ∀i : Fin 34,x (-26+↑i.val)=glyph a i.val := by
  simp only [Detector.fires,alert,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rfl

variable {a : Record} {x : Row} {f : Labels} {s : Stream}

theorem gate (h : (alert a).fires x) : key.fires x := by
  apply (header x).mpr
  intro i
  have e := (glyph_iff x a).mp h ⟨27+i.val,by omega⟩
  dsimp only at e
  rwa [glyph,if_neg (by omega),if_neg (by omega),show 27+i.val-27=i.val by omega,
    show (-26:Int)+↑(27+i.val:Nat)=1+↑i.val by omega] at e

theorem pins (h : (alert a).fires x) : sense x 0 a := by
  have e := (glyph_iff x a).mp h
  constructor
  · exact e ⟨0,by decide⟩
  have l : ∀b,(clock b 1).testBit 25=b := by decide
  exact (e ⟨26,by decide⟩).trans (l _)

theorem returning (h : Free f) (e : sense (row f) 0 a) : (alert a).fires (row f) := by
  have q : f 0=a.payload := (literal f 0).symm.trans e.2
  apply (glyph_iff _ _).mpr
  rintro ⟨i,hi⟩
  dsimp only
  rw [glyph]
  split
  · subst i;exact e.1
  split
  · have z := strip f 0 (i-1) (by omega)
    rwa [q,show 26*(0:Int)+↑(i-1:Nat)-25= -26+↑i by omega] at z
  have p : Head (row f) := (header _).mp ((timed h 0).mpr rfl)
  have g := p ⟨i-27,by omega⟩
  dsimp only at g
  rwa [show (1:Int)+↑(i-27:Nat)= -26+↑i by omega] at g

theorem Has.detect (h : Has f s) (t : Nat) (a : Record) :
    (alert a).fires (run (row f) t) ↔ ∃k,t=period*k ∧ s k=a := by
  constructor
  · intro l
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero ((timed h.1 t).mp (gate l))
    exact ⟨k,rfl,by simpa using (h.inOrder k 0 a).mp (pins l)⟩
  rintro ⟨k,rfl,u⟩
  have e := (h.inOrder k 0 a).mpr (by simpa)
  rw [conveyor] at e ⊢
  exact returning (h.moved k).1 e

def look (x : Row) (j : Int) : Row := fun i => x (port j+i)
def view (f : Labels) (j : Int) : Labels := fun p => f (17*j+p)

theorem Has.view (h : Has f s) (j : Int) :
    Has (Reel.view f j) (fun n => s (n-j)) := by
  refine ⟨⟨fun p e => h.1.1 _ (by omega),fun p e => h.1.2 _ (by omega)⟩,?_,?_⟩
  · intro i
    rw [Reel.view,show 17*j+ -17*i= -17*(i-j) by omega,h.2.1]
  intro i
  rw [Reel.view,show 17*j+(-17*i-1)= -17*(i-j)-1 by omega,h.2.2]

theorem translate (f : Labels) (t : Nat) (j : Int) :
    look (run (row f) t) j=run (row (view f j)) t := by
  funext i
  rw [look,shifted,shifted,now,now,braid,braid,lane,lane,view,
    show (port j+i+25-↑t)/26=17*j+(i+25-↑t)/26 by unfold port;omega,
    show (port j+i+25-↑t)%26=(i+25-↑t)%26 by unfold port;omega]

theorem Has.station (h : Has f s) (t : Nat) (j : Int) (a : Record) :
    (alert a).fires (look (run (row f) t) j) ↔ ∃k,t=period*k ∧ s (↑k-j)=a := by
  rw [translate]
  exact (h.view j).detect t a

end Rule30.ForwardLoom.Reel
