import Rule30.CopperSkeinSignal

/-! The literal first operand is consumed physically. The very next logical operation supplies both the phase-four generated head and the running agreement flag. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo hiding State
open ForwardLoom.Bobbin.Fifo.Lace (Pairs tag)
open Weft (digits)

def position (p : Pairs) := 2*p.length+1
def pre (p : Pairs) (a : Bool) := commands p++[store a]
def trial (u p : Pairs) := place (2*u.length) (position p)+4

def live (u : Pairs) := run (pick (digits u))
def afterEdit (u p : Pairs) :=
  altered (pick (digits u)) (tick (position p)) (trial u p)

def beforeBit (r : Nat → Row) (u p : Pairs) :=
  r (tick (position p)) (trial u p)
def carryBit (r : Nat → Row) (u p : Pairs) :=
  r (tick (position p+1)) (place (2*u.length) (position p+1)+4)
def afterBit (r : Nat → Row) (u p : Pairs) :=
  r (tick (position p+1)) (place (2*u.length) (position p+1)+6)

theorem stem (p : Pairs) (a : Bool) :
    (pre p a).length=position p ∧ 0<(pre p a).length := by
  rw [pre,List.length_append,width,List.length_singleton,position];omega

theorem front (p v : Pairs) (a b : Bool) :
    commands (tag p v a b)=pre p a++test b::commands v := by
  rw [tag,append,pair,pre,List.append_assoc,List.singleton_append]

theorem readPin {p : Pairs} (g : Lace.same p) (a : Bool) :
    (pre p a).foldl applyTo .first=pin a := by
  rw [pre,List.foldl_append,(passes p .first).mpr ⟨rfl,(Weft.accept p).mpr g⟩]
  rfl

theorem loc (p v : Pairs) (a b : Bool) :
    (pre p a++test b::commands v).length=2*(tag p v a b).length := by
  rw [←front,width]

theorem unedited {p : Pairs} (g : Lace.same p) (v : Pairs) (a b : Bool) :
    let u := tag p v a b
    beforeBit (live u) u p=a ∧
      carryBit (live u) u p=(a==b) ∧ afterBit (live u) u p=((!a)&&b) := by
  dsimp only [beforeBit,carryBit,afterBit,trial,live]
  rw [masks,start,front]
  have l := indicators (pre p a) (test b::commands v)
  have z := indicators (pre p a++[test b]) (commands v)
  dsimp only at l z
  rw [loc,(stem p a).1,readPin g] at l
  rw [List.append_assoc,List.singleton_append,loc,
    show (pre p a++[test b]).length=position p+1 by rw [List.length_append,(stem p a).1];rfl,
    List.foldl_append,readPin g] at z
  rw [l.1,z.1,z.2]
  cases a <;> cases b <;> decide

theorem edited {p : Pairs} (g : Lace.same p) (v : Pairs) (a b : Bool) :
    let u := tag p v a b
    beforeBit (afterEdit u p) u p=(!a) ∧
      carryBit (afterEdit u p) u p=((!a)==b) ∧ afterBit (afterEdit u p) u p=(a&&b) := by
  dsimp only
  constructor
  · have e := (unedited g v a b).1
    unfold beforeBit live at e
    rw [beforeBit,afterEdit,altered,if_neg (by omega),Nat.sub_self,run,switchBit,if_pos rfl,e]
  have z := surface (pre p a) (stem p a).2 (test b) (commands v) a (readPin g a)
  dsimp only [demo] at z
  rw [loc,(stem p a).1] at z
  dsimp only [carryBit,afterBit,afterEdit,trial]
  rw [masks,start,front,z.1,z.2]
  cases a <;> cases b <;> decide

end Rule30.Copper.Skein
