import Rule30.DoubleRelayBobbinTrackSoloFenceReefIssue

/-! One finite command strip east of the detector. Both outcomes of the three-input selector, and every intermediate map, yield the same first two lows and a later raw answer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Script (Maps Cmd Token verdict token compile)
open Script.Cmd (select)

def pad (fs : Maps) := 1+(4-(3*fs.length+3)%5)
def work (fs : Maps) := compile fs++List.replicate (pad fs) select
def blocks (fs : Maps) := 1+(3*fs.length+3)/5
def launch (fs : Maps) : Int := 255*↑(blocks fs)+2
def distance (fs : Maps) := 16*blocks fs
def landing (fs : Maps) := 30*blocks fs
def call (fs : Maps) := 510*blocks fs+5
def output (fs : Maps) (y : Row) := verdict fs (result y (launch fs))

theorem length (fs : Maps) : (work fs).length+3=5*blocks fs := by
  rw [work,List.length_append,Script.length,List.length_replicate,pad,blocks]
  omega

theorem nonempty (fs : Maps) : 0<blocks fs := by unfold blocks;omega

private theorem repeatSelect (n : Nat) (q : Token) :
    Script.eval (List.replicate (n+1) select) q=token (Script.bit q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Script.eval,ih,Script.applyTo,Script.truth]

theorem evaluate (fs : Maps) (b : Bool) :
    Script.eval (work fs) (token b)=token (verdict fs b) := by
  rw [work,Script.append,Script.machine,pad,Nat.add_comm 1,repeatSelect]
  rfl

def Equipped (fs : Maps) (x : Row) := Ready x (launch fs) (select::work fs)

def board (fs : Maps) (y : Row) : Row :=
  fun i => if i<launch fs then field (select::work fs) (i-launch fs) else y i

theorem installed (fs : Maps) (y : Row) : Equipped fs (board fs y) := by
  intro i l
  rw [Script.atSite,board,if_pos (by omega),show launch fs+i-launch fs=i by omega]

theorem east (fs : Maps) (y : Row) {i : Int} (l : launch fs≤i) : board fs y i=y i := by
  rw [board,if_neg (by omega)]

theorem controls (fs : Maps) (y z : Row) {i : Int} (l : i<launch fs) :
    board fs y i=board fs z i := by rw [board,board,if_pos l,if_pos l]

theorem original (fs : Maps) (y : Row) : output fs (board fs y)=output fs y := by
  rw [output,output,result,result,east _ _ (by omega),east _ _ (by omega),
    east _ _ (by omega)]

variable {fs : Maps} {x : Row}

theorem Equipped.lands (h : Equipped fs x) :
    Header (run x (landing fs)) (distance fs) (output fs x) := by
  have a : Ready x (launch fs) (select::work fs) := h
  have e := a.next.2.send (Script.capture a.next.1) (evaluate fs _)
  have g := length fs
  dsimp only at e
  rw [←run_add,show 6+(Script.ticks (work fs)+12)=landing fs by unfold Script.ticks landing;omega,
    show launch fs-3-Script.drift (work fs)-6=endSite (distance fs) by
      unfold launch Script.drift endSite distance;omega] at e
  exact ⟨e.1,e.2⟩

theorem Equipped.common (h : Equipped fs x) {i : Int} (l : i≤(landing fs:Int)+1) :
    x i=stock i := by
  have g : ∀j<endSite (distance fs),run x (landing fs) j=stock (j+3*↑(landing fs)) := by
    intro j u
    rw [h.lands.ready j u]
    unfold endSite distance landing
    exact cycle (by omega)
  have e := backGate (x:=x) (t:=landing fs) (j:=endSite (distance fs)) 0
    (by intro j u;rw [Int.add_zero,g j u]) (by unfold endSite distance landing;omega)
    (by unfold landing;omega) i (by unfold landing endSite distance at *;omega)
  simpa only [Int.add_zero] using e

theorem Equipped.first (h : Equipped fs x) : First x (call fs) := by
  have g := attach (x:=x) (t:=landing fs) (fun i l => h.common (by omega))
    (h.lands.first (by have := nonempty fs;unfold distance;omega))
  rw [show landing fs+(30*distance fs+5)=call fs by unfold landing distance call;omega] at g
  exact g

theorem Equipped.read (h : Equipped fs x) :
    run x (call fs+12) 0=output fs x := by
  have p : 0<distance fs := by have := nonempty fs;unfold distance;omega
  have e := h.lands.answer p (by unfold distance;omega)
  rw [←run_add,show landing fs+(30*distance fs+5+12)=call fs+12 by
    unfold landing distance call;omega] at e
  exact e

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
