import Rule30.MovingReelMarchEchoHistory

/-!
A diagnostic only. A change of the generated cell at offset 137
from the archive origin leaves the probe aligned. Both branches
reach the opposite archive after a single further write.
-/
namespace Rule30.MovingReel.March.Echo
open Watched.Control (build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across)
open ForwardLoom.Braid (view view_run)
open Center.Reverse (word)

def toggled (b : Bool) : Segment := ⟨255,(archive (!b)).value ^^^ 2^137⟩

def fresh (b : Bool) : Segment := if b then ⟨96,0x20c453329c74ef86d38003a1⟩ else ⟨96,0xbec30058faa2cf868f0003a1⟩

def diagnosticLog (b : Bool) : Log :=
  if b then [
    (0x3240af,⟨99,0x32f523232fc8eeabcfd7f98f7⟩),
    (0x3024f80,⟨103,0x1277acf1932962aa4f6aaf98f7⟩),
    (0xe8c0ff,⟨102,0x21f6520798b0e24fbf38a72000⟩),
    (0x1821e01,⟨107,0x72bf259e3c5d384dcaa596eb027⟩),
    (0x986407,⟨111,0x10fa8a705ac1a774859b2e4978f7⟩),
    (0x11c8ddf,⟨109,0x4f1f137695dbc6586d3cbbd98f7⟩),
    (0x278003f,⟨111,0x36b6434ef422f76bbbe0d6f7d8f7⟩),
    (0x82702f,⟨114,0x3bed7afdbd2e3b00d8da511a0d000⟩),
    (0x231248a,⟨118,0x1938adc2c88019578eb17d620e6027⟩),
    (0x3f014c4,⟨120,0x6902ae3d29236a1f188d6cf21d78f7⟩),
    (0x3f00c1f,⟨120,0x3873af306ebe0341da463295ef98f7⟩),
    (0xb80009,⟨127,0x6921c1af45e952e900bc0979d74f98f7⟩),
    (0x229fe80,⟨128,0x556b16285b28ab4886763d44e3ef2000⟩),
    (0x206001,⟨137,0x3022fab3cd7528353f07c9ccbb608e6027⟩),
    (0x380d1d3,⟨138,0x2c42f5b38d21d9403d008e0cc8af21d78f7⟩),
    (0x18c09d3,⟨140,0x9c218afdd1fe599bb06a2d5416dd5ef98f7⟩),
    (0x21fcc07,⟨140,0xbc47fe8f505f0e6c3cf38840979d74f98f7⟩),
    (0x380013f,⟨143,0x2d48189e67e0ac20b94602fe3d44e3ef2000⟩),
    (0xbc00c3,⟨147,0x236f32bf2221edb31d54707c9ccbb608e6027⟩),
    (0x20a1780,⟨152,0xa4ad2d09d4ae47c97c9d5008e0cc8af21d78f7⟩),
    (0x2401c82,⟨158,0x1056824c1d8635d3823e9b06a2d5416dd5ef98f7⟩),
    (0x3d1ffff,⟨149,0x2a03fd27ba713523d83cf38840979d74f98f7⟩)]
  else [
    (0x2642086,⟨101,0x5a0a7ffe06ee7d72b76f98f7⟩),
    (0x30f4807,⟨103,0x14eb415b4a3d7411e5c74f98f7⟩),
    (0x3239827,⟨104,0xa37b193a7ac0fb14ee3ef2000⟩),
    (0x13801ff,⟨104,0xaa2ac8321699690cbb608e6027⟩),
    (0x8600f3,⟨108,0xe4344ca3ca2d4fb3c8af21d78f7⟩),
    (0x33026e6,⟨109,0xaa72ab620055754116dd5ef98f7⟩),
    (0x2040257,⟨114,0x18de28f3e305992a00979d74f98f7⟩),
    (0xe02427,⟨118,0x36dfa74d034cea86763d44e3ef2000⟩),
    (0x110b33f,⟨118,0x58bc667cc053f07c9ccbb608e6027⟩),
    (0x27f0840,⟨121,0x96d2b1998403d008e0cc8af21d78f7⟩),
    (0x25c0303,⟨125,0x196cc684ca79bb06a2d5416dd5ef98f7⟩),
    (0x27903f,⟨126,0x1a67910ba036c3cf38840979d74f98f7⟩),
    (0x218407f,⟨128,0x502a0db7ac20b94602fe3d44e3ef2000⟩),
    (0x2472051,⟨132,0x23bb05ddedb31d54707c9ccbb608e6027⟩),
    (0x20e001f,⟨136,0x49e8ee4a2dc97c9d5008e0cc8af21d78f7⟩),
    (0x1e8001f,⟨139,0x6180f6e35d3823e9b06a2d5416dd5ef98f7⟩),
    (0xe3ddcf,⟨135,0x2dd27ba713523d83cf38840979d74f98f7⟩),
    (0x3c0e103,⟨138,0x36c5608d1307f1f94602fe3d44e3ef2000⟩),
    (0xc42db1,⟨140,0x5fccace1358ab31d54707c9ccbb608e6027⟩),
    (0x36086f,⟨142,0x3854f955dae7c97c9d5008e0cc8af21d78f7⟩),
    (0x25e000a,⟨147,0x22cb174686dd3823e9b06a2d5416dd5ef98f7⟩),
    (0x2c1ffff,⟨140,0x8843b3c8713523d83cf38840979d74f98f7⟩)]

set_option maxRecDepth 12000
set_option maxHeartbeats 6800000

theorem changedOK (b : Bool) :
    valid (fresh b) (meet b) beginPart (diagnosticLog b)=true := by
  cases b <;> decide +kernel

theorem changedReads (b : Bool) (j : Nat) (l : j<11) :
    sample (diagnosticLog b++endLog b) b j=true := by
  have e : ∀i : Fin 11,sample (diagnosticLog b++endLog b) b i.val=true := by
    cases b <;> decide +kernel
  exact e ⟨j,l⟩

theorem changedStored (b : Bool) : Runs commands (fresh b) (archive b) :=
  Runs.join (sound (changedOK b)) (sound (endOK b))

def counterfactual (p : Row) (b : Bool) :=
  view (build (wire (toggled b).value 91 (pad p)) (toggled b).value) 1

def response (p : Row) (b : Bool) :=
  view (build (pad p) (walk (toggled b).value 91)) (-22)

theorem aligned (b : Bool) (p : Row) :
    wire (archive false).value 91 (pad p)=wire (toggled b).value 91 (pad p) := by
  apply Watched.Control.Motion.Vault.Ray.common
  have e : (List.range 91).all (fun i=>
      readout (archive false).value i == readout (toggled b).value i)=true := by
    cases b <;> decide +kernel
  intro i l
  exact eq_of_beq (List.all_eq_true.mp e i (List.mem_range.mpr l))

theorem freshWord (p : Row) (b : Bool) : Has (response p b) (fresh b) := by
  rw [Has,show (fresh b).width=96 by cases b <;> rfl]
  rw [Center.words_equal (y:=response (fun _=>false) b) (b:=0) (fun i _=>by
    rw [response,response,view,view,build,build]
    split
    · rw [pad,pad,if_pos (by omega),if_pos (by omega)]
    rfl)]
  cases b <;> decide +kernel

variable {z p : Row} {b : Bool}

theorem changedReturn (w : West z (probe p)) (h : Has z (toggled b)) :
    West (view (run z 91) 68) p ∧ Has (view (run z 91) 68) (fresh b) := by
  have pre (j : Int) (l : j<255) : z j=counterfactual p b j := by
    by_cases d : j<0
    · rw [w _ d,probe,counterfactual,view,build,if_pos (by omega),aligned b,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [counterfactual,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega,
      ←show word z 0 (toggled b).width=(toggled b).value from h,
      Center.word_bit _ _ (by rw [show (toggled b).width=255 by cases b <;> rfl];omega),
      show (0:Int)+↑j.toNat=j by omega]
  have post (j : Int) (l : j<96) : view (run z 91) 68 j=response p b j := by
    rw [view,light_cone (y:=counterfactual p b) (fun i _ g=>pre i (by omega)),counterfactual,view_run,
      view,response,view,←across,Diagonal.Packets.Ground.right,
      show (1:Int)+(68+j)= -22+j+↑(91:Nat) by omega]
  constructor
  · intro j l
    rw [post _ (by omega),response,view,build,if_pos (by omega),pad,if_neg (by omega),
      show (22:Int)-↑(-(-22+j)).toNat=j by omega]
  rw [Has,Center.words_equal (y:=response p b) (b:=0)
    (fun i g=>post _ (by rw [show (fresh b).width=96 by cases b <;> rfl] at g;omega))]
  exact freshWord p b

def flip (z : Row) : Row := fun j=>if j=137 then !z j else z j

theorem injected (h : Has z (archive b)) : Has (flip z) (toggled (!b)) := by
  have m : word z 0 255=(archive b).value := by
    rw [Has,show (archive b).width=255 by cases b <;> rfl] at h
    exact h
  rw [Has,toggled,Bool.not_not]
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases f : j<255
  · rw [Center.word_bit _ _ f,←m,Nat.testBit_xor,Nat.testBit_two_pow,
      Center.word_bit _ _ f,flip]
    by_cases g : 137=j
    · subst j;simp
    simp [g,show (j:Int)≠137 by omega]
  have u : (archive b).value ^^^ 2^137<2^255 := by cases b <;> decide +kernel
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),←Nat.mod_eq_of_lt u,
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false f,Bool.false_and,Bool.false_and]

def nextEdited (z : Row) := view (run (flip (station z 57)) 91) 68

theorem Ready.trigger {again : Bool} (h : Ready z again b) :
    West (nextEdited z) rail ∧ Has (nextEdited z) (fresh (!b)) := by
  have a := h.written
  apply changedReturn _ (injected a.2)
  intro j l
  rw [flip,if_neg (by omega)]
  exact a.1 j l

end Rule30.MovingReel.March.Echo
