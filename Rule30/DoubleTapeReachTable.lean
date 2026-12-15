import Rule30.DoubleTapeBranchFixed
set_option Elab.async false

/-! Two fixed rows followed for 64 operations. The intermediate
words are a kernel certificate, with seven entries per source line. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

def reachTrail (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => reachTrail (evolve (v ||| (stockWord <<< 31)) 101 &&& 2147483647) i

def verifyTrail (x z : Nat) : List Nat → Bool
  | [] => reachTrail x 160 == z
  | y::ys => (reachTrail x 160 == y) && verifyTrail y z ys

def startWord (v : Bool) := if v then 223209080 else 223192696
def endWord (v : Bool) := if v then 223209156 else 223192697

def reachWords : Bool → List Nat
  | false => [222498718,222929554,222736574,223124327,222476471,222882133,222815401,
              223183098,222506234,222921760,222732257,223127892,222467391,222877652,
              222809057,223198732,222502850,222934318,222734303,223117327,222470882,
              222886682,222820195,223187360,222508127,222927659,222725866,223133234,
              222463818,222873655,222811822,223191206,222496938,222930509,222738022,
              223124822,222478071,222882998,222815059,223184490,222505223,222920879,
              222730744,223129476,222466661,222876035,222809511,223198084,222501758,
              222933357,222732949,223119307,222471184,222887373,222818878,223188003,
              222507581,222928675,222724736,223131659,222462401,222874768,222811129]
  | true  => [222523132,222945579,222750926,223143728,222492832,222863963,222794605,
              223200250,222513699,222939606,222742185,223140663,222484368,222860479,
              222805054,223215592,222525039,222950968,222754014,223149784,222489793,
              222868450,222793225,223204381,222517698,222942900,222744997,223137362,
              222482163,222857680,222801160,223207748,222522165,222947028,222752708,
              223141937,222493793,222864384,222794876,223200754,222514278,222941153,
              222740647,223141327,222482574,222860009,222804257,223213820,222524171,
              222949685,222753506,223148383,222488587,222868837,222791884,223204134,
              222518834,222941193,222746483,223135916,222480570,222859053,222800358]

private theorem joinTrail {x y z : Nat} {l r : List Nat}
    (a : verifyTrail x y l=true) (b : verifyTrail y z r=true) :
    verifyTrail x z (l++y::r)=true := by
  induction l generalizing x with
  | nil =>
    rw [verifyTrail] at a
    rw [List.nil_append,verifyTrail,a,b]
    rfl
  | cons u us ih =>
    rw [verifyTrail,Bool.and_eq_true] at a
    rw [List.cons_append,verifyTrail,Bool.and_eq_true]
    exact ⟨a.1,ih a.2⟩

/- Split kernel checks into pairs of operations. -/
section
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
private theorem check000 : verifyTrail 223192696 222929554 [222498718]=true := by decide +kernel
private theorem check001 : verifyTrail 222929554 223124327 [222736574]=true := by decide +kernel
private theorem check002 : verifyTrail 223124327 222882133 [222476471]=true := by decide +kernel
private theorem check003 : verifyTrail 222882133 223183098 [222815401]=true := by decide +kernel
private theorem check004 : verifyTrail 223183098 222921760 [222506234]=true := by decide +kernel
private theorem check005 : verifyTrail 222921760 223127892 [222732257]=true := by decide +kernel
private theorem check006 : verifyTrail 223127892 222877652 [222467391]=true := by decide +kernel
private theorem check007 : verifyTrail 222877652 223198732 [222809057]=true := by decide +kernel
private theorem check008 : verifyTrail 223198732 222934318 [222502850]=true := by decide +kernel
private theorem check009 : verifyTrail 222934318 223117327 [222734303]=true := by decide +kernel
private theorem check010 : verifyTrail 223117327 222886682 [222470882]=true := by decide +kernel
private theorem check011 : verifyTrail 222886682 223187360 [222820195]=true := by decide +kernel
private theorem check012 : verifyTrail 223187360 222927659 [222508127]=true := by decide +kernel
private theorem check013 : verifyTrail 222927659 223133234 [222725866]=true := by decide +kernel
private theorem check014 : verifyTrail 223133234 222873655 [222463818]=true := by decide +kernel
private theorem check015 : verifyTrail 222873655 223191206 [222811822]=true := by decide +kernel
private theorem check016 : verifyTrail 223191206 222930509 [222496938]=true := by decide +kernel
private theorem check017 : verifyTrail 222930509 223124822 [222738022]=true := by decide +kernel
private theorem check018 : verifyTrail 223124822 222882998 [222478071]=true := by decide +kernel
private theorem check019 : verifyTrail 222882998 223184490 [222815059]=true := by decide +kernel
private theorem check020 : verifyTrail 223184490 222920879 [222505223]=true := by decide +kernel
private theorem check021 : verifyTrail 222920879 223129476 [222730744]=true := by decide +kernel
private theorem check022 : verifyTrail 223129476 222876035 [222466661]=true := by decide +kernel
private theorem check023 : verifyTrail 222876035 223198084 [222809511]=true := by decide +kernel
private theorem check024 : verifyTrail 223198084 222933357 [222501758]=true := by decide +kernel
private theorem check025 : verifyTrail 222933357 223119307 [222732949]=true := by decide +kernel
private theorem check026 : verifyTrail 223119307 222887373 [222471184]=true := by decide +kernel
private theorem check027 : verifyTrail 222887373 223188003 [222818878]=true := by decide +kernel
private theorem check028 : verifyTrail 223188003 222928675 [222507581]=true := by decide +kernel
private theorem check029 : verifyTrail 222928675 223131659 [222724736]=true := by decide +kernel
private theorem check030 : verifyTrail 223131659 222874768 [222462401]=true := by decide +kernel
private theorem check031 : verifyTrail 222874768 223192697 [222811129]=true := by decide +kernel
private theorem check100 : verifyTrail 223209080 222945579 [222523132]=true := by decide +kernel
private theorem check101 : verifyTrail 222945579 223143728 [222750926]=true := by decide +kernel
private theorem check102 : verifyTrail 223143728 222863963 [222492832]=true := by decide +kernel
private theorem check103 : verifyTrail 222863963 223200250 [222794605]=true := by decide +kernel
private theorem check104 : verifyTrail 223200250 222939606 [222513699]=true := by decide +kernel
private theorem check105 : verifyTrail 222939606 223140663 [222742185]=true := by decide +kernel
private theorem check106 : verifyTrail 223140663 222860479 [222484368]=true := by decide +kernel
private theorem check107 : verifyTrail 222860479 223215592 [222805054]=true := by decide +kernel
private theorem check108 : verifyTrail 223215592 222950968 [222525039]=true := by decide +kernel
private theorem check109 : verifyTrail 222950968 223149784 [222754014]=true := by decide +kernel
private theorem check110 : verifyTrail 223149784 222868450 [222489793]=true := by decide +kernel
private theorem check111 : verifyTrail 222868450 223204381 [222793225]=true := by decide +kernel
private theorem check112 : verifyTrail 223204381 222942900 [222517698]=true := by decide +kernel
private theorem check113 : verifyTrail 222942900 223137362 [222744997]=true := by decide +kernel
private theorem check114 : verifyTrail 223137362 222857680 [222482163]=true := by decide +kernel
private theorem check115 : verifyTrail 222857680 223207748 [222801160]=true := by decide +kernel
private theorem check116 : verifyTrail 223207748 222947028 [222522165]=true := by decide +kernel
private theorem check117 : verifyTrail 222947028 223141937 [222752708]=true := by decide +kernel
private theorem check118 : verifyTrail 223141937 222864384 [222493793]=true := by decide +kernel
private theorem check119 : verifyTrail 222864384 223200754 [222794876]=true := by decide +kernel
private theorem check120 : verifyTrail 223200754 222941153 [222514278]=true := by decide +kernel
private theorem check121 : verifyTrail 222941153 223141327 [222740647]=true := by decide +kernel
private theorem check122 : verifyTrail 223141327 222860009 [222482574]=true := by decide +kernel
private theorem check123 : verifyTrail 222860009 223213820 [222804257]=true := by decide +kernel
private theorem check124 : verifyTrail 223213820 222949685 [222524171]=true := by decide +kernel
private theorem check125 : verifyTrail 222949685 223148383 [222753506]=true := by decide +kernel
private theorem check126 : verifyTrail 223148383 222868837 [222488587]=true := by decide +kernel
private theorem check127 : verifyTrail 222868837 223204134 [222791884]=true := by decide +kernel
private theorem check128 : verifyTrail 223204134 222941193 [222518834]=true := by decide +kernel
private theorem check129 : verifyTrail 222941193 223135916 [222746483]=true := by decide +kernel
private theorem check130 : verifyTrail 223135916 222859053 [222480570]=true := by decide +kernel
private theorem check131 : verifyTrail 222859053 223209156 [222800358]=true := by decide +kernel
end

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem reachTable (v : Bool) :
    verifyTrail (startWord v) (endWord v) (reachWords v)=true := by
  cases v
  · have h := joinTrail (joinTrail
      (joinTrail (joinTrail (joinTrail check000 check001) (joinTrail check002 check003)) (joinTrail (joinTrail check004 check005) (joinTrail check006 check007)))
      (joinTrail (joinTrail (joinTrail check008 check009) (joinTrail check010 check011)) (joinTrail (joinTrail check012 check013) (joinTrail check014 check015)))) (joinTrail
      (joinTrail (joinTrail (joinTrail check016 check017) (joinTrail check018 check019)) (joinTrail (joinTrail check020 check021) (joinTrail check022 check023)))
      (joinTrail (joinTrail (joinTrail check024 check025) (joinTrail check026 check027)) (joinTrail (joinTrail check028 check029) (joinTrail check030 check031))))
    exact h
  · have h := joinTrail (joinTrail
      (joinTrail (joinTrail (joinTrail check100 check101) (joinTrail check102 check103)) (joinTrail (joinTrail check104 check105) (joinTrail check106 check107)))
      (joinTrail (joinTrail (joinTrail check108 check109) (joinTrail check110 check111)) (joinTrail (joinTrail check112 check113) (joinTrail check114 check115)))) (joinTrail
      (joinTrail (joinTrail (joinTrail check116 check117) (joinTrail check118 check119)) (joinTrail (joinTrail check120 check121) (joinTrail check122 check123)))
      (joinTrail (joinTrail (joinTrail check124 check125) (joinTrail check126 check127)) (joinTrail (joinTrail check128 check129) (joinTrail check130 check131))))
    exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
