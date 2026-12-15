import Rule30.ForwardLoomDrumJack

/-!
There is one fixed neutral block for each raw frame, followed by one
literal for each regenerated symbol. A literal has nine identical
tests. Each match adds 306 ticks, or one record of extra distance.
-/
namespace Rule30.ForwardLoom.Drum
open Weave Weave.Block

def hit (s c : Bool) := (c==s).toNat
def count (s : Bool) : List Bool → Nat
  | [] => 0
  | c::w => hit s c + count s w

def spacer := [turn,turn,turn,turn]
def neutral : Nat → List Block
  | 0 => []
  | n+1 => spacer ++ neutral n

def train : List Bool → List Block
  | [] => []
  | c::w => program (List.replicate 9 (some c)) ++ train w

def lead := triple true
def main (w : List Bool) := lead ++ (train w ++ [erase])
def track (w : List Bool) := neutral w.length ++ main w

def loads (s : Bool) (w : List Bool) := 14+141*w.length+count s w
def stage (s : Bool) (w : List Bool) := 4194+30537*w.length+306*count s w
def gate (n : Nat) : Int := 90+12609*↑n
def edge (n : Nat) : Int := 5268+52542*↑n
def cut (s : Bool) (w : List Bool) := 19481+184932*w.length+1401*count s w

theorem neutral_eq (s : Bool) (n : Nat) :
    width (neutral n)=4968*n ∧ offset (neutral n)=128*n ∧
    state (neutral n) s=s ∧ time (neutral n) s=3816*n := by
  have e : width spacer=4968 ∧ offset spacer=128 ∧ state spacer s=s ∧ time spacer s=3816 := by
    cases s <;> decide
  induction n with
  | zero => simp [neutral,width,offset,state,time]
  | succ n ih =>
    rw [neutral,width_add,offset_add,state_add,time_add,e.1,e.2.1,e.2.2.1,e.2.2.2]
    exact ⟨by omega,by omega,ih.2.2.1,by omega⟩

theorem single (s c : Bool) :
    let v := program (List.replicate 9 (some c))
    width v=34965 ∧ offset v=819 ∧ state v s=s ∧ time v s=26721+306*hit s c := by
  cases s <;> cases c <;> decide +kernel

theorem train_eq (s : Bool) (w : List Bool) :
    width (train w)=34965*w.length ∧ offset (train w)=819*w.length ∧
    state (train w) s=s ∧ time (train w) s=26721*w.length+306*count s w := by
  induction w with
  | nil => simp [train,width,offset,state,time,count]
  | cons c w ih =>
    obtain ⟨a,b,d,e⟩ := single s c
    rw [train,width_add,offset_add,state_add,time_add,a,b,d,e,List.length_cons,count]
    exact ⟨by omega,by omega,ih.2.2.1,by omega⟩

theorem initial (s : Bool) :
    width lead=3885 ∧ offset lead=91 ∧ state lead s=s ∧
    width [erase]=1293 ∧ offset [erase]=22 ∧ state [erase] s=false ∧
    latency s+time lead s+time [erase] s=4194 := by
  cases s <;> decide +kernel

theorem table (s : Bool) (w : List Bool) :
    width (track w)=5178+39933*w.length ∧ offset (track w)=113+947*w.length ∧
    state (track w) s=false ∧ latency s+time (track w) s=stage s w := by
  obtain ⟨u,v,z,p,q,r,l⟩ := initial s
  obtain ⟨a,b,c,d⟩ := neutral_eq s w.length
  obtain ⟨e,f,g,h⟩ := train_eq s w
  simp only [track,main,width_add,offset_add,time_add,state_add,z,c,g,r,stage]
  exact ⟨by omega,by omega,trivial,by omega⟩

theorem geometry (s : Bool) (w : List Bool) :
    edge w.length-↑(width (track w))=gate w.length ∧
    (13+offset (track w))%34=(2+(gate w.length).toNat)%34 ∧
    gate w.length+↑(stage s w)=306*↑(loads s w) ∧
    stage s w+1095*loads s w=cut s w+43 ∧ cut s w%1401=1268 := by
  obtain ⟨a,b,_⟩ := table s w
  unfold edge gate stage loads cut
  omega

end Rule30.ForwardLoom.Drum
