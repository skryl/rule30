import Rule30.PentaPitchWirePilotFront

/-! Exact first words of the ordinary row at the actual contact sites.
Each test is centered on a pin and extends six cells on either side. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
open Rule30.Two.Feedback
open Recurrent Control Packet Plan.Packed Routing.Op
open Five.Dwell (profile)
set_option Elab.async false
set_option maxRecDepth 4096


def base : Row := fun i => if i<0 then profile i else false
def seed : Row := fun i => base (i-835)

theorem right (i : Int) (e : 835≤i) : seed i=false := by
  rw [seed,base,if_neg (by omega)]

theorem left (i : Int) (e : i< -38) : seed (i-12238)=seed i := by
  rw [seed,base,if_pos (by omega),profile,if_pos (by omega),
    seed,base,if_pos (by omega),profile,if_pos (by omega),
    show i-12238-835-92=i-835-92-12238 by omega,Recurrent.periodic _ (by omega)]

theorem ready : LeftEq base profile := fun _ l => if_pos l

def word (x : Row) (i : Int) (late : Bool) :=
  decide (∀j : Fin 13,(key late).testBit j.val=x (i-6+j.val))

theorem read (x : Row) (i : Int) (late : Bool) :
    word x i late=true ↔ Has x (i-6) 13 (key late) := by
  rw [word,decide_eq_true_eq]
  exact ⟨fun f j l => f ⟨j,l⟩, fun f j => f j.val j.isLt⟩

theorem localEq (x y : Row) (i : Int)
    (h : ∀j,i-6≤j → j≤i+6 → x j=y j) (late : Bool) :
    word x i late=word y i late := by
  apply Bool.eq_iff_iff.mpr
  rw [read,read]
  constructor
  · intro b j u
    rw [b j u,h _ (by omega) (by omega)]
  intro b j u
  rw [b j u,h _ (by omega) (by omega)]

theorem atPin (t k : Nat) (late : Bool) :
    word (run seed t) (pin k) late=true ↔
      Has (run base t) (-842-6*(↑(3*k:Nat))) 13 (key late) := by
  rw [read]
  constructor
  · intro a j u
    rw [a j u];unfold seed;rw [translate]
    congr 1;unfold pin;omega
  intro a j u
  rw [a j u];unfold seed;rw [translate]
  congr 1;unfold pin;omega

theorem first (late : Bool) (k : Nat) :
    word (run seed (39*k+wait late)) (pin k) late=true ∧
    ∀t,t<39*k+wait late → word (run seed t) (pin k) late=false := by
  constructor
  · rw [atPin,show 39*k=13*(3*k) by omega]
    exact reach ready late _
  intro t b
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [atPin]
  exact silent ready late _ (by omega)

theorem middle (k r : Nat) (l : r≤8) (u : 0<r) :
    word (run seed (39*k+r)) (pin k) false=false := by
  have table : ∀a : Fin 9, 0<a.val →
      ¬∀j : Fin 13, (key false).testBit j.val=
        (evolve window a.val).testBit (12358-a.val+j.val) := by decide +kernel
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [atPin,show 39*k=13*(3*k) by omega]
  intro f
  apply table ⟨r,by omega⟩ u
  intro j
  have h := loaded.after (m:=12376) r (by omega)
  rw [f j.val j.isLt,show -842-6*(↑(3*k:Nat))+(j.val:Int)=
        -842+(j.val:Int)-6*↑(3*k:Nat) by omega,west ready (by omega) _ _ (by omega),
      h _ (by dsimp;omega)]
  congr 1
  dsimp
  omega

end Rule30.Penta.Pitch.Wire.Pilot
