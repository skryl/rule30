import Rule30.CompassBellCrestGlimpseMask

/-!
The middle cell together with either its two neighbors or a
single more distant partner gives the same first indication.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Queue.Flare (Band bit fixed back)
open Queue.Flare.Port (Ready Waiting Call request firstRequest hold spark)
open Center.Reverse (word short)

def sign (a : Int) : Detector := ⟨a+4,[false,true,false],by decide⟩
def pair (a : Int) (x : Row) := x (a-1)=true ∧ x (a+5)=true
def dark (a : Int) (x : Row) := ¬(sign a).fires x ∧ ¬pair a x
def lit (a : Int) (x : Row) := (sign a).fires x ∧ pair a x

variable {x : Row} {a : Int} {j t : Nat}

theorem fires (a : Int) (x : Row) :
    (sign a).fires x ↔ x (a+4)=false ∧ x (a+5)=true ∧ x (a+6)=false := by
  have v : a+5=a+4+1 := by omega
  have u : a+6=a+4+2 := by omega
  rw [v,u]
  constructor
  · intro h
    have l : x (a+4+0)=false := h ⟨0,by change 0<3;decide⟩
    rw [Int.add_zero] at l
    exact ⟨l,h ⟨1,by change 1<3;decide⟩,h ⟨2,by change 2<3;decide⟩⟩
  rintro ⟨b,c,d⟩ ⟨i,hi⟩
  change i<3 at hi
  match i with
  | 0 => change x (a+4+0)=false;rw [Int.add_zero,b]
  | 1 => exact c
  | 2 => exact d
  | _+3 => omega

theorem absent (h : Waiting x a) (u : Nat) (l : u<11) :
    dark a (run x u) := by
  have b := h.mid u (by omega)
  let z := word (run x u) (a+5) 11
  have hz : z<2048 := short _ _ 11
  have m : (hold u).testBit z=true := b.2
  rw [dark,fires,pair]
  constructor
  · rintro ⟨p,r,s⟩
    rw [b.1 _ (by omega),show 52+39*↑u+(a+4-(a+5))=51+39*↑u by omega] at p
    have e : z%4=1 := by
      rw [show z%4=word (run x u) (a+5) 2 from Queue.Flare.Port.shrink _ _ 11 2 (by decide),
        word,r,word,show a+5+1=a+6 by omega,s,word]
      rfl
    have g : (hold u).testBit (4*(z/4)+1)=false := missing ⟨u,l⟩ p ⟨z/4,by omega⟩
    rw [show 4*(z/4)+1=z by omega,m] at g
    exact Bool.false_ne_true g.symm
  rintro ⟨p,r⟩
  rw [b.1 _ (by omega),show 52+39*↑u+(a-1-(a+5))=46+39*↑u by omega] at p
  have e : z%2=1 := by
    rw [show z%2=word (run x u) (a+5) 1 from Queue.Flare.Port.shrink _ _ 11 1 (by decide),
      word,r,word]
    rfl
  have g : (hold u).testBit (2*(z/2)+1)=false := apart ⟨u,l⟩ p ⟨z/2,by omega⟩
  rw [show 2*(z/2)+1=z by omega,m] at g
  exact Bool.false_ne_true g.symm

theorem mid (h : Call x a) (t : Nat) (l : t≤5) :
    Band (run x t) a (47+39*↑t) 9 (spark t) := by
  induction t with
  | zero =>
    refine ⟨h.1,?_⟩
    rw [run,h.2]
    decide
  | succ t ih =>
    have v := (ih (by omega)).next (fixed (by decide) (Queue.Flare.Port.emit ⟨t,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (47:Int)+39*↑t+39=47+39*↑(t+1:Nat) by omega] at v
    exact v

theorem prior (h : Call x a) (t : Nat) (l : t<5) : dark a (run x t) := by
  have b := mid h t (by omega)
  have e := sparkBefore ⟨t,l⟩ ⟨word (run x t) a 9,short ..⟩ b.2
  dsimp only at e
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at e
  rw [dark,fires,pair,b.1 (a-1) (by omega),
    show 47+39*↑t+(a-1-a)=46+39*↑t by omega]
  exact e

theorem shown (h : Call x a) : lit a (run x 5) := by
  have b := mid h 5 (by decide)
  have e := sparkAt ⟨word (run x 5) a 9,short ..⟩ b.2
  dsimp only at e
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at e
  rw [lit,fires,pair,b.1 (a-1) (by omega),
    show 47+39*↑(5:Nat)+(a-1-a)=46+39*↑(5:Nat) by omega]
  exact ⟨e,by decide,e.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
