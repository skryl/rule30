import Rule30.PentaTollSwiftBootTable

/-! Restart directly after the first sweep. The actual starting
row now has one fixed periodic left background and a blank right
background. Only the interval [0,8+T) varies. Its bits are obtained
by finite ordinary evolution of a finite western initialization.
No search for a period depending on the word is needed. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Diagonal.Packets.Spatial (encode)
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def time (w : List Token) := length*width w
def ticks := length*Nine.fixed.period
def wall := row cards echo
def outside (i : Int) := if i<0 then wall i else false
def base := Diagonal.Packets.Spatial.encode wall ticks (2*ticks) 0 (fun _ => outside)
def setup := Eye.appendInput base Preload.zeros

theorem cycle : Fixed cards echo 0 Nine.fixed.period := by
  refine ⟨Nine.fixed.pos,?_⟩
  rw [Nat.zero_add]
  have u := Nine.fixed.aligned
  apply sameSupply (by omega)
  · intro i
    rw [Nat.add_comm,Nat.zero_add,periodic.2.2]
  intro i
  rw [show (Nine.fixed.period+i)/3=i/3+Nine.fixed.period/3*1 by omega,repeats,Nat.zero_add]

theorem wallBuilt : base.row []=outside := by
  have h := cycle.determined
  rw [Nat.zero_add] at h
  apply h.encoded (m:=0) (f:=fun _ => outside)
  · intro i l
    rw [outside,if_pos l,wall]
  intro i l
  rw [outside,if_neg (by omega)]

theorem edge : base.start []+↑(base.data []).length=0 := by
  simp only [base,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem cone {x y : Row} {a : Int} (e : ∀i,a≤i → x i=y i) (t : Nat) :
    ∀i,a+t≤i → run x t i=run y t i := by
  induction t with
  | zero => simpa [run] using e
  | succ t ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem beyond {x : Row} (h : ∀i : Int,8≤i → x i=false) (t : Nat) :
    ∀i : Int,8+t≤i → run x t i=false := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro i l
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

def trial (w : List Token) : Row := fun i =>
  if i < -↑(time w) then false
  else if i<0 then build cards (menu w) 0 (width w) i else row cards (menu w) i

theorem bounded (w : List Token) (i : Int) (h : i < -↑(time w) ∨ 8≤i) : trial w i=false := by
  rcases h with h|h
  · rw [trial,if_pos h]
  rw [trial,if_neg (by omega),if_neg (by omega),row,if_neg (by omega),if_neg (by omega)]

theorem agree (w : List Token) (i : Int) (l : -↑(time w)≤i) : trial w i=board w i := by
  rw [trial,if_neg (by omega),board,stock,(fixed w).built]
  split
  · rename_i a
    rw [row,if_pos a]
    exact (pins cards (menu w) 0 (width w) i l a).symm
  rfl

def patch (w : List Token) :=
  List.ofFn (fun i : Fin (8+time w) => run (trial w) (time w) i.val)
def armed (w : List Token) := setup.row (patch w)

theorem size (w : List Token) : (patch w).length=8+length*(Nine.fixed.period+9*(Nine.fixed.period*w.length)) := by
  rw [patch,List.length_ofFn,time,width,delay]
  congr 2
  omega

theorem restart (w : List Token) : armed w=run (board w) (time w) := by
  funext i
  rw [armed,setup]
  by_cases a : i<0
  · have c := common w 0 i a
    rw [Nat.mul_zero,Nat.add_zero] at c
    rw [Eye.appendInput_left _ _ _ _ (by rw [edge];exact a),wallBuilt,outside,if_pos a,
      wall,row,if_pos a,time,c]
    rfl
  have g := Eye.appendInput_right base Preload.zeros (patch w) i.toNat
  rw [edge,show (0:Int)+↑i.toNat=i by omega] at g
  rw [g]
  split
  · simp only [patch,List.getElem_ofFn,show (↑i.toNat:Int)=i by omega]
    exact cone (agree w) _ _ (by omega)
  rename_i h
  rw [patch,List.length_ofFn] at h
  rw [beyond (east w) _ _ (by omega)]
  simp [Period.read,Preload.zeros]

theorem cost (w : List Token) :
    (setup.data (patch w)).length+setup.left.bits.length≤ticks+2^(2*ticks)+8+time w := by
  have b : (base.data []).length+base.left.bits.length≤ticks+0+2^(2*ticks) :=
    Diagonal.Packets.Spatial.budget _ _ _ _ _ _
  simp only [setup,Eye.appendInput,List.length_append,patch,List.length_ofFn]
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot
