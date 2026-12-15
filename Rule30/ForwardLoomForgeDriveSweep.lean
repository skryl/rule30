import Rule30.ForwardLoomForgeDriveTape
import Rule30.ForwardLoomForgeDriveVeto

/-! One stationary head per sweep, with n slots in each sweep.
Station 0 always reads the first generated train. For the ordinary
loop, the next such station is n port spacings farther east. -/
namespace Rule30.ForwardLoom.Forge.Drive

def station (n j : Nat) := j*n
def visit (n j i : Nat) := n+station n j+i
def beginAt (n j i : Nat) := period*visit n j i+16
def readAt (w : Word) (j i : Nat) := run (board w) (beginAt w.length j i)
def writeAt (w : Word) (j i : Nat) := run (readAt w j i) 51

variable {w : Word} {i j : Nat} (q : Unmarked w)

theorem written (w : Word) (j i : Nat) :
    writeAt w j i=run (board w) (period*visit w.length j i+67) := by
  rw [writeAt,readAt,beginAt,←run_add]

theorem atStation (n j i : Nat) :
    ↑(visit n j i)-↑(station n j)=↑n+(↑i : Int) := by
  unfold visit
  omega

include q

theorem queueAt (u : Admitted w j) (l : i<w.length) :
    let z := writeAt w j i
    let a := ↑(station w.length j)+(↑i : Int)
    (epoch w (depth w j i)).tape=fifo z w.length a i ∧
    (epoch w (depth w j (i+1))).tape=fifo z w.length a (i+1) := by
  dsimp only
  rw [written,show ↑(station w.length j)+(↑i : Int)=
      ↑(visit w.length j i)-↑w.length by unfold visit;omega]
  exact ⟨state q _ _ u (by omega),state q _ _ u (by omega)⟩

theorem bypass (j : Nat) (g : w[i]?=some false) :
    let p : Int := station w.length j
    let z := writeAt w j i
    inlet (readAt w j i) p=[] ∧ ¬Active z p ∧ fresh z p=[] ∧
      depth w j (i+1)=depth w j i := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp g
  have h := atStation w.length j i
  have v := slot_pair q h l
  rw [e] at v
  dsimp only
  rw [written,local_active q h,g,readAt,beginAt,board,entered,←board,
    show period*visit w.length j i+16+51=period*visit w.length j i+67 by omega,
    depth_succ l,e]
  exact ⟨v.1,by decide,v.2,rfl⟩

theorem active_command (u : Admitted w j) (g : w[i]?=some true) :
    let d := depth w j i
    let p : Int := station w.length j
    let z := writeAt w j i
    let v := atPort z p
    inlet (readAt w j i) p=(epoch w d).tape.take 2 ∧
      emitted (epoch w d)=[] ∧ fresh z p=emitted (epoch w (d+1)) ∧
      (alarm.fires v ↔ marked (epoch w (d+1))) ∧
      (valid.fires v ↔ ¬marked (epoch w (d+1))) ∧
      Active z p ∧ depth w j (i+1)=d+2 := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp g
  have h := atStation w.length j i
  have v := live_pair q h g
  have r := pairCommands q u g
  obtain ⟨a,b⟩ := lights q (station w.length j) (period*visit w.length j i+67)
  rw [local_ticket h,g] at a b
  dsimp only
  rw [written,readAt,beginAt,board,entered,←board,
    show period*visit w.length j i+16+51=period*visit w.length j i+67 by omega,
    depth_succ l,e,r.1,r.2.1,b,a,v.1,v.2,marked,r.2.2.2.1,local_active q h,g]
  cases odd w.length <;> simp

theorem recurrence (h : w.length%2=0) (l : 0<w.length) (j i : Nat) :
    let z := writeAt w j i
    let x := readAt w (j+1) i
    x=run z (period*w.length-51) ∧
      inlet x (station w.length (j+1))=fresh z (station w.length j) := by
  have e : station w.length (j+1)=station w.length j+w.length := by
    simp [station,Nat.add_mul]
  have d : beginAt w.length (j+1) i=
      period*visit w.length j i+67+(period*w.length-51) := by
    unfold beginAt visit period
    rw [e]
    omega
  dsimp only
  rw [readAt,written,d,run_add,e,Int.natCast_add]
  exact ⟨rfl,handoff q h _ _ _ l⟩

end Rule30.ForwardLoom.Forge.Drive
