import Rule30.LampStopOctaveHalfTriadCheck
import Rule30.LampStopOctaveHalfGateEdit

/-!
Reusing the first arithmetic operation's pulse. Its longer certified
prefix feeds a seven-cell section running at period 272. All eight
cases have a first departure and leave the unbounded high part in
the output delay. At one common age the previous arithmetic cells and
the next operand coexist in an eleven-cell register.
-/
namespace Rule30.LampStop.Octave.Half.Triad
open HiddenFollow.Phase (eff)
open HiddenFollow.Phase.Tap (plane)
open HiddenFollow.Phase.Bridge (Arrival)
open HiddenTile (Strip tick)
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)

def digit (k : Nat) : Fin 8 := ⟨k%8,by omega⟩
def date (k : Nat) := 272*(k/8)+previous (digit k)
def arrival (k : Nat) := date k+lag (digit k)
def ready (j : Int) (y : Row) : Row := fun i =>
  if i<j-7 then y i else (101:Nat).testBit (i-(j-7)).toNat
def board (j : Int) (y : Row) := Gate.board j true (ready (j-169) y)
def Signal (x : Row) (j : Int) (k : Nat) :=
  Band.Flight edge x j (arrival k) (width (digit k)) (output (digit k))

variable {x y : Row} {j : Int} {k : Nat}

theorem split (k : Nat) : low (digit k)=parity k ∧ middle (digit k)=Gate.second k ∧
    high (digit k)=parity (k/4) ∧ time k=272*(k/8)+start (digit k) := by
  simp only [low,middle,high,digit,time,start,Gate.second,parity]
  simp only [show k%8%2=k%2 by omega,show k%8/2%2=k/2%2 by omega,
    show k%8/4%2=k/4%2 by omega]
  exact ⟨trivial,trivial,trivial,by omega⟩

theorem stable (i : Nat) :
    layer i<2^7 ∧ eff (layer i)=edge i ∧
    ∀r : Fin 4,eff r.val=Gate.edge true i →
      tick (2^7*r.val+layer i)%2^7=layer (i+1) := by
  have z := checked ⟨i%272,by omega⟩
  dsimp only [layer,edge,Gate.edge] at z ⊢
  rw [Nat.mod_mod,show i%272%136=i%136 by omega,show (i%272+1)%272=(i+1)%272 by omega] at z
  exact z

theorem wideFront (h : Front x j (time k) (parity k))
    (w : Strip x (j-5) 5 (Gate.seed true)) :
    Band.Flight (Gate.edge true) x (j-5) (date k) (inputWidth (digit k)) (input (digit k)) := by
  obtain ⟨l,m,_,e⟩ := split k
  obtain ⟨z,r⟩ := Gate.course h w
  have g := Gate.joint z h.2
  rw [show Gate.arm true k=Gate.second k by
    unfold Gate.arm Gate.active;cases Gate.second k <;> decide,←m,←l] at g
  rw [show date k=time k+Gate.age (middle (digit k)) (low (digit k)) by
    rw [date,previous,e,Nat.add_assoc]]
  apply Band.flight r g (wide (digit k))
  intro i
  rw [Gate.edge,Gate.edge,m,
    show (Gate.residue (Gate.second k)+i)%136=(time k+i)%136 by rw [Gate.stage];omega]

theorem joint (h : Band.Flight (Gate.edge true) x j (date k)
    (inputWidth (digit k)) (input (digit k))) (w : Strip x (j-7) 7 101) :
    Band.Idle edge x (j-7) (date k) ∧
    Strip (frame x (date k)) (j-7) (7+inputWidth (digit k)) (word (digit k)) := by
  obtain ⟨b,z⟩ := Band.idle (by decide) stable w h.1
  have g := HiddenTile.Pace.join b h.2 (stable (date k)).1
  have e : layer (date k)=layer (previous (digit k)) := by
    unfold layer
    rw [show date k%272=previous (digit k)%272 by unfold date;omega]
  rw [e] at g
  exact ⟨z,g⟩

theorem process (h : Band.Flight (Gate.edge true) x j (date k)
    (inputWidth (digit k)) (input (digit k))) (w : Strip x (j-7) 7 101) :
    Signal x (j-7) k ∧ Strip (frame x (time k+10)) (j-7) 11 (contact (digit k)) := by
  obtain ⟨z,g⟩ := joint h w
  constructor
  · apply Band.flight z g (forward (digit k)).1
    intro i
    rw [edge,edge,show (previous (digit k)+i)%272=(date k+i)%272 by unfold date;omega]
  have f : Has (view (frame x (date k)) (j-7)) 0 (7+inputWidth (digit k)) (word (digit k)) := by
    intro i l
    rw [view,Int.zero_add]
    exact (g i l).symm
  obtain ⟨r,_⟩ := (TagRelay.Sixteen.Ending.begin f).advance (reach (digit k))
  have l : Gate.age (middle (digit k)) (low (digit k))≤10 :=
    (by decide : ∀a d,Gate.age a d≤10) _ _
  have e := (split k).2.2.2
  rw [plane,←Ruler.add,show date k+(10-Gate.age (middle (digit k)) (low (digit k)))=time k+10 by
    unfold date previous;omega] at r
  intro i l
  have p := r i l
  rw [Int.zero_add] at p
  exact p.symm

theorem issue (h : ∀i,i<j → x i=board j y i) (a : Arrival x j 30 .high (34*k)) :
    Signal x (j-176) k ∧ Strip (frame x (time k+10)) (j-176) 11 (contact (digit k)) := by
  have r := wideFront (Half.issue h a) (Gate.installed h)
  have b : Strip x (j-164-5-7) 7 101 := by
    intro i l
    rw [h _ (by omega),board,Gate.board,Half.west _ _ _ (by omega),
      Gate.ground,if_pos (by omega),ready,if_neg (by omega),
      show (j-164-5-7+↑i-(j-169-7)).toNat=i by omega]
  rw [show j-176=j-164-5-7 by omega]
  exact process r b

theorem departed (h : Signal x j k) : ¬Band.Pair edge (frame x (arrival k)) j (arrival k) := by
  intro b
  obtain ⟨q,u,f⟩ := b.small
  have z := h.2
  have g : eff q.val=eff (output (digit k)) := by
    have p : q.val%4=output (digit k)%4 := by
      change q.val%2^2=output (digit k)%2^2
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : i<2
      · have := (forward (digit k)).2.1
        rw [←u _ l,←z _ (by omega)]
      simp [l]
    rw [eff,eff,p,show q.val%2=output (digit k)%2 by omega]
  rw [g,edge,show arrival k%272=(previous (digit k)+lag (digit k))%272 by
    unfold arrival date;omega] at f
  exact (forward (digit k)).2.2 f

end Rule30.LampStop.Octave.Half.Triad
