import Rule30.TrackSpoolSpindleWatchFourChip

/-!
A complete equal-size compiler. Each 8-bit truth table selects a
triple of primitives. Kernel reduction verifies every function at
each of its four inputs. No function is specialized to the data
present at run time.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan (Part)
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
set_option Elab.async false

abbrev Op := State → State
def code (f : Op) : Fin 256 :=
  ⟨(f 0).val+4*(f 1).val+16*(f 2).val+64*(f 3).val,by omega⟩

theorem applyCode (f : Op) (q : State) : lookup (code f).val q=f q := by
  apply Fin.ext
  have z : q=0 ∨ q=1 ∨ q=2 ∨ q=3 :=
    (by decide : ∀q : State,q=0 ∨ q=1 ∨ q=2 ∨ q=3) q
  rcases z with rfl | rfl | rfl | rfl <;>
    simp [lookup,code,show (3:State).val=3 by rfl] <;> omega

-- Three little-endian nibbles per function. Each is an index in the chip library.
def table : Nat := 0xa44472a40184471a90410168aa0a004530639661081809634704a24013924a1736703162a60306239222391161230923460a10892351a20700382010450381454822352020830037965251851955971907131910060330867282960920281924404a91400393440783040940a307017700000262601209004a07820419417807547509a40a06607276309a0616341557403722a82223730651761620a81762147681123610682530390160220326943691340505300271207606903344533581a70430452350a61723a83332451143825813061331860053070710771100720650760631140045765240200632560370890380826812a807637666803846848448408000808a08773530318203610326706835208102438715720505105715142542508509620162272319221820308313609619301059539702611309019a16905506441226005275319026256409838533208610523102705613718010818705730515002455409279312809529329896415803636a05705419509805a0954

def script (n : Fin 256) (i : Nat) : Chip :=
  ⟨((table >>> (12*n.val+4*i))%16)%11,Nat.mod_lt _ (by decide)⟩
def execute (n : Fin 256) (q : State) :=
  action (script n 2) (action (script n 1) (action (script n 0) q))

theorem valid : ∀n : Fin 256,∀q : State,execute n q=lookup n.val q := by
  decide +kernel

def compile (f : Op) := [chip (script (code f) 0),chip (script (code f) 1),chip (script (code f) 2)]

theorem size (f : Op) : StripPlan.width (compile f)=69 := rfl

variable {x : Row} {j : Int} {q : State} {ps : List Part} {f : Op}

theorem transform (h : Port x j q) (s : StripPlan.Ready x j (compile f++ps)) :
    Port (frame x 42) (j-69) (f q) ∧ StripPlan.Ready (frame x 42) (j-69) ps := by
  simp only [compile,List.cons_append,List.nil_append] at s
  obtain ⟨a,t⟩ := step h s
  obtain ⟨b,r⟩ := step a t
  obtain ⟨g,u⟩ := step b r
  have e := (valid (code f) q).trans (applyCode f q)
  unfold execute at e
  rw [e] at g
  rw [show frame x 42=frame (frame (frame x 14) 14) 14 by rw [←Ruler.add,←Ruler.add],
    show j-69=j-23-23-23 by omega]
  exact ⟨g,u⟩

end Rule30.TrackSpool.Spindle.Watch.Four
