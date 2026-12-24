import Rule30.CouplerStripeForgeCharge

/-! Six launch alignments. Each starts with one of the two
ten-cell inverse gates. Four ticks turn the western region into
a stationary stripe followed by a parity flag and then zeros. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Slot := Fin 6
def slot (b : Nat) : Slot := ⟨b%6,by omega⟩
structure Form where
  pairs : Nat
  offset : Nat
  header : Nat
  alternate : Bool

def form (u : Slot) : Form :=
  match u.val with
  | 0 => ⟨6,3,0x29e3,false⟩
  | 1 => ⟨8,2,0x72e3,false⟩
  | 2 => ⟨5,1,0xa2e3,false⟩
  | 3 => ⟨8,0,0x169e3,true⟩
  | 4 => ⟨6,3,0x29e3,true⟩
  | _ => ⟨8,0,0x169e3,false⟩

def base (u : Slot) : Nat := 2*(form u).pairs
def west (u : Slot) : Row := fun j =>
  if j≤0 then stripe j else if j≤16 then (form u).header.testBit j.toNat
  else Duplex.carrier (j+↑(form u).offset)

def empty (b : Nat) : Row := fun j =>
  if j≤0 then stripe j else if j=1 then digit b else false

def Six (f : Row) := ∀i j : Int,i%6=j%6 → f i=f j

theorem Six.evolves {f : Row} (h : Six f) (t : Nat) : Six (run f t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i j p
    rw [run,step,step,ih (i-1) (j-1) (by omega),ih i j p,
      ih (i+1) (j+1) (by omega)]

theorem Six.clear {f : Row} (h : Six f)
    (a : ∀i : Slot,run f 4 i.val=false) (j : Int) : run f 4 j=false := by
  let u : Slot := ⟨(j%6).toNat,by omega⟩
  rw [h.evolves 4 j u.val (by dsimp [u];omega)]
  exact a _

theorem carrier (j : Int) : run Duplex.carrier 4 j=false := by
  apply Six.clear (f:=Duplex.carrier) _ _ j
  · intro i k p
    rw [Duplex.carrier,Duplex.carrier,p]
  · decide +kernel

open Center.Reverse (word)

theorem inverse (u : Slot) : Stripe.Gate (west u) stripe 1 := by
  have g : ∀v : Slot,word (west v) 1 10=0xf1 ∨ word (west v) 1 10=0x171 :=
    by decide +kernel
  exact ⟨alternating,by decide,fun _ l => if_pos (by omega),g u⟩

theorem offset (u : Slot) :
    10≤base u ∧ base u≤16 ∧ (base u+origin u.val+(form u).offset)%6=
      if (form u).alternate then 2 else 0 := by
  revert u
  decide +kernel

theorem western (u : Slot) (j : Int) :
    run (west u) 4 j=empty u.val (j-↑(base u)) := by
  have short : ∀v : Slot,∀k : Fin 20,
      run (west v) 4 (↑k.val+1)=empty v.val (↑k.val+1-↑(base v)) := by decide +kernel
  by_cases p : j≤0
  · have c (t : Nat) : ∀i≤(2:Int)*↑(0:Nat),run (west u) t i=stripe i := by
      induction t with
      | zero => exact fun _ l => if_pos (by omega)
      | succ t ih => exact Duplex.advance ih
    rw [c 4 _ (by omega),empty,if_pos (by omega)]
    simp [stripe,base]
    omega
  by_cases q : j≤20
  · let i : Fin 20 := ⟨(j-1).toNat,by omega⟩
    have g := short u i
    rw [show (↑i.val:Int)+1=j by dsimp [i];omega] at g
    exact g
  have b := offset u
  have g := Duplex.shifted (x:=west u) (y:=Duplex.carrier) (d:= -↑(form u).offset)
    (a:=j-4+↑(form u).offset) (b:=j+4+↑(form u).offset)
    (fun i l _ => by
      rw [west,if_neg (by omega),if_neg (by omega),
        show -(↑(form u).offset:Int)+i+↑(form u).offset=i by omega])
    4 (j+↑(form u).offset) (by omega) (by omega)
  rw [show -(↑(form u).offset:Int)+(j+↑(form u).offset)=j by omega,carrier] at g
  rw [g,empty,if_neg (by omega),if_neg (by omega)]

end Rule30.WriteChain.Forge
