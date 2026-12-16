import Rule30.DoubleRelayBobbinTrackSoloFenceReefReport

/-! A finite row compiler with one fixed period-fifteen exterior on both sides. The program occupies a finite interval east of the observer. The input changes only its last three sites. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Script
open Cmd
abbrev Maps := List (Token → Token)

def pad (fs : Maps) := 4-(3*fs.length)%5
def script (fs : Maps) := select::(compile fs++List.replicate (pad fs) select)
def blocks (fs : Maps) := 1+(3*fs.length)/5
def distance (fs : Maps) := 14*blocks fs
def launch (fs : Maps) : Int := 225*↑(blocks fs)+2
def deadline (fs : Maps) := 450*blocks fs+5
def program (fs : Maps) (y : Row) := load (launch fs) (script fs) y
def verdict (fs : Maps) (v : Bool) := bit (fs.foldl (fun a f => f a) (token v))

theorem size (fs : Maps) : (script fs).length=5*blocks fs := by
  rw [script,List.length_cons,List.length_append,List.length_replicate,length]
  unfold blocks pad
  omega

theorem layout (fs : Maps) : start (distance fs) (script fs)=launch fs ∧
    date (distance fs) (script fs)=deadline fs ∧ enough (distance fs) (script fs) := by
  have a : 0<blocks fs := by unfold blocks;omega
  simp only [enough,start,endSite,date,launch,ticks,drift,distance,deadline,size]
  omega

theorem prepared (fs : Maps) (y : Row) :
    Ready (program fs y) (start (distance fs) (script fs)) (script fs) := by
  rw [(layout fs).1]
  exact loaded _ _ _

theorem common (fs : Maps) (y : Row) {i : Int} (l : i<2) : program fs y i=stock i :=
  (prepared fs y).constant (by rw [size];omega)
    (by rw [size];unfold distance endSite;omega)

theorem literal (fs : Maps) (y : Row) {i : Int} (l : launch fs≤i) :
    program fs y i=y i := east l

theorem same (fs : Maps) (x y : Row) {i : Int} (l : i<launch fs) :
    program fs x i=program fs y i := by
  rw [program,program,load,load,if_pos l,if_pos l]

private theorem padding (m : Nat) (s : Token) :
    bit (eval (List.replicate m select) s)=bit s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,eval,ih,applyTo,truth]

theorem controlled (fs : Maps) (y : Row) :
    Decision (program fs y) (deadline fs) (verdict fs (result y (launch fs))) := by
  have z := layout fs
  have e := (prepared fs y).hearMux z.2.2
  rw [show (select::(compile fs++List.replicate (pad fs) select))=script fs from rfl,
    z.2.1,z.1,append,padding,machine,program,input] at e
  exact e

/-- The user supplies precisely the three operand sites. All other
free positions are set to the original phase of the same stock. -/
def patch (d : Int) (a b c : Bool) : Row := fun i =>
  if i=d then a else if i=d+1 then b else if i=d+2 then c else stock i

def seed (fs : Maps) (a b c : Bool) := program fs (patch (launch fs) a b c)

theorem finite (fs : Maps) (a b c : Bool) (i : Int) (l : i<2 ∨ launch fs+2<i) :
    seed fs a b c i=stock i := by
  rcases l with h|h
  · exact common fs _ h
  rw [seed,literal _ _ (by omega),patch,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem pins (fs : Maps) (a b c : Bool) :
    seed fs a b c (launch fs)=a ∧ seed fs a b c (launch fs+1)=b ∧
      seed fs a b c (launch fs+2)=c := by
  rw [seed,literal _ _ (by omega),literal _ _ (by omega),literal _ _ (by omega)]
  simp only [patch,if_pos,if_neg]
  simp [show launch fs+1≠launch fs by omega,show launch fs+2≠launch fs by omega,
    show launch fs+2≠launch fs+1 by omega]

theorem response (fs : Maps) (a b c : Bool) :
    Decision (seed fs a b c) (deadline fs) (verdict fs (gate a b c)) := by
  have k := controlled fs (patch (launch fs) a b c)
  have v : result (patch (launch fs) a b c) (launch fs)=gate a b c := by
    simp [result,patch,show launch fs+1≠launch fs by omega,show launch fs+2≠launch fs by omega,
      show launch fs+2≠launch fs+1 by omega]
  rw [v] at k
  exact k

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
