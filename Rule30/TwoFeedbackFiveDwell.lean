import Rule30.TwoFeedbackFiveWire

/-!
A background for the five-state rotation command. It rejoins the
ordinary recurring background with a phase change of 92 after
873 cells. The same synchronizing barriers therefore bound the
effect of prepending arbitrary commands.
-/
namespace Rule30.Two.Feedback.Five.Dwell
open Recurrent Recurrent.Line Control Packet Plan.Packed Routing.Op

private def head : Nat :=
  0x892959c838e10ef7c7f5aa3dad7a3905d83c956a456f57e92e513afb30ef56f52669eeaad657bd233bfab2f98700266deeb7cbb17f8ec4e8aa439c3d175db91fcaafe104bcf8c5d248eff5f9e69253c2c4f9e2706fb47db7d3786572d30be495aa62dcbb29879794fee7df7cd3

def profile : Row := fun i =>
  if i < -873 then ground (i-92) else head.testBit (i+873).toNat

private def sample := join 1 26 (ring >>> 11519) head

private theorem window : Has profile (-899) 906 sample := by
  have a : Has profile (-899) 26 (ring >>> 11519) := by
    intro i hi
    rw [Nat.testBit_shiftRight,profile,if_pos (by omega),ground,if_pos (by omega),
      show ((-899+(i:Int)-92+272)%12238).toNat=11519+i by omega]
  have b : Has profile (-873) 880 head := by
    intro i hi
    rw [profile,if_neg (by omega),show (-873+(i:Int)+873).toNat=i by omega]
  exact a.append b

private theorem present : (Dense.cmd (code false)).Present profile := by
  have h : ∀ i : Fin 19, Nat.testBit 140453 i.val = head.testBit (854+i.val) := by
    decide +kernel
  intro i hi
  change i < 19 at hi
  change Nat.testBit 140453 i = profile (-19+i)
  rw [profile,if_neg (by omega),show (-19+(i:Int)+873).toNat=854+i by omega]
  exact h ⟨i,hi⟩

theorem cycle : LeftEq (Dense.cmd (code false) |>.turn profile) profile := by
  intro i hi
  change run profile 13 (i+13-19)=_
  rw [show i+13-19=i-6 by omega]
  by_cases lo : -880 ≤ i
  · have output := (window.after (m:=880) 13 (by decide)).replace (m:=880)
      (by decide) (b:=sample >>> 19) (by decide +kernel)
    have e := (output (i+880).toNat (by omega)).symm
    rw [Nat.testBit_shiftRight,window _ (by omega),show -899+↑(13:Nat)+↑(i+880).toNat=i-6 by omega,
      show -899+↑(19+(i+880).toNat)=i by omega] at e
    exact e
  have a : run profile 13 (i-6)=run (fun j => ground (j-92)) 13 (i-6) := by
    apply light_cone
    intro j _ h
    exact if_pos (by omega : j < -873)
  rw [a,translate,show i-6-92=i-92-6 by omega,profile,if_pos (by omega)]
  exact Recurrent.left (x:=ground) (fun _ _ => rfl) _ (by omega)

private theorem one {r : Row} (h : LeftEq r profile) :
    LeftEq ((Dense.cmd (code false)).load r) profile := by
  have safe : (Dense.cmd (code false)).Safe := Dense.shielded (by decide +kernel)
  intro i hi
  apply recover safe (ready safe r).1 present (n:=(-i).toNat) _ i
  · omega
  · exact hi
  intro j _ hj
  rw [(ready safe r).2 j hj,h j hj,cycle j hj]

theorem hold (n : Nat) : LeftEq (load (List.replicate n false) profile) profile := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [List.replicate_succ,load]
    exact one (one (one ih))

/-- A 211-cell stride divides the period. Check one sequence of
    thirteen synchronizing triples for each of the 58 phases. -/
private def marks (k : Fin 58) : List Nat := [
  [21,28,38,42,60,92,97,101,126,139,152,163,171],
  [3,31,52,82,90,93,100,105,114,124,128,134,150],
  [3,13,19,27,48,55,61,65,69,72,77,96,100],
  [8,27,44,58,62,66,73,80,107,110,117,127,144],
  [37,40,43,50,63,76,81,85,97,111,116,141,159],
  [1,8,24,37,49,55,66,72,79,84,110,115,120],
  [7,16,23,28,44,47,51,65,68,79,83,91,102],
  [6,14,17,26,29,43,61,64,82,85,102,106,117],
  [8,11,18,41,45,59,66,74,78,94,108,121,131],
  [0,42,60,67,72,76,81,102,105,121,126,161,166],
  [11,16,21,27,36,47,56,70,80,90,93,118,126],
  [2,8,13,26,33,74,87,108,119,122,131,140,149],
  [3,7,18,24,33,47,50,94,100,108,117,120,133],
  [9,22,32,36,55,70,80,92,96,99,113,128,141],
  [2,5,11,19,25,29,38,43,47,58,99,120,150],
  [4,19,27,32,54,58,61,80,83,87,124,133,140],
  [5,9,15,25,40,52,64,76,79,83,95,112,126],
  [1,5,11,17,23,49,53,64,69,105,108,111,118],
  [1,7,11,29,61,66,70,95,108,121,132,140,151],
  [0,21,51,59,62,69,74,83,93,97,103,119,128],
  [25,34,41,49,52,55,85,90,94,97,104,109,115],
  [6,13,27,31,35,42,49,76,79,86,96,113,127],
  [1,6,9,12,19,28,34,40,46,53,60,66,76],
  [3,22,28,44,58,61,65,71,75,79,84,89,95],
  [4,20,29,33,51,61,74,96,105,119,131,134,139],
  [5,10,16,26,41,56,63,71,74,86,96,100,115],
  [0,14,28,31,42,47,63,71,76,81,90,100,104],
  [11,29,36,41,45,50,71,74,90,95,130,135,138],
  [4,7,16,19,36,49,66,79,86,105,113,127,130],
  [6,15,21,31,43,56,77,88,91,100,109,118,123],
  [13,17,20,29,35,40,63,69,77,86,89,102,116],
  [0,16,20,24,39,49,61,65,68,82,97,110,116],
  [31,36,39,47,53,72,80,97,105,132,142,152,155],
  [0,6,15,23,27,30,49,52,56,93,102,109,117],
  [0,19,24,32,42,46,81,87,110,113,127,157,162],
  [21,24,30,34,45,61,74,77,80,87,104,109,117],
  [0,11,17,30,35,39,64,77,90,101,109,120,161],
  [2,20,28,31,38,43,52,62,66,72,88,97,101],
  [3,10,18,21,24,54,59,63,66,73,78,84,94],
  [0,3,11,18,25,32,45,48,55,65,82,96,99],
  [5,10,18,23,34,46,59,66,108,113,121,131,138],
  [10,21,62,83,113,121,124,131,136,145,155,159,165],
  [1,13,44,50,58,79,86,92,96,100,103,108,127],
  [0,5,9,14,25,32,40,43,55,65,69,84,87],
  [16,23,35,42,50,59,69,72,81,85,92,99,122],
  [15,32,39,55,68,80,86,97,103,110,115,141,146],
  [7,11,30,39,47,75,78,82,96,99,110,114,122],
  [0,9,28,32,36,46,57,60,69,78,87,92,100],
  [0,10,19,27,38,50,90,97,105,109,125,139,152],
  [9,16,23,29,39,48,78,83,87,91,102,105,111],
  [1,6,16,22,41,49,66,74,101,111,121,124,149],
  [11,15,23,34,57,64,105,118,139,150,153,162,171],
  [1,10,15,18,24,50,56,79,82,96,126,131,135],
  [3,13,18,22,30,43,46,49,56,73,78,86,91],
  [3,6,12,20,34,42,46,59,70,78,89,130,151],
  [3,18,22,25,31,39,56,59,66,69,81,112,118],
  [2,19,32,46,56,71,83,95,107,110,114,126,143],
  [27,32,36,42,48,54,80,84,95,100,136,139,142]][k.val]!

private def cells (k : Fin 58) :=
  (join 1 12238 ring ring >>> (85+211*k.val)) &&& ones 211

set_option maxHeartbeats 3000000 in
private theorem tests (k : Fin 58) :
    (marks k).length=13 ∧ Routing.Sync.test 211 (cells k) 0 192 (marks k)=true := by
  decide +revert +kernel

private def index (n : Nat) : Fin 58 :=
  ⟨((53-(n:Int))%58).toNat,by omega⟩

private theorem seen (n : Nat) : Has profile (-1150-211*(n:Int)) 211 (cells (index n)) := by
  let phantom : Row := fun i => ring.testBit (i%12238).toNat
  have a : Has phantom 0 12238 ring := by
    intro i hi
    unfold phantom
    rw [show ((0+(i:Int))%12238).toNat=i by omega]
  have b : Has phantom (0+↑(12238:Nat)) 12238 ring := by
    intro i hi
    unfold phantom
    rw [show ((0+↑(12238:Nat)+(i:Int))%12238).toNat=i by omega]
  intro i hi
  rw [cells,Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight,
    a.append b _ (by have e := (index n).isLt;omega),profile,if_pos (by omega),
    ground,if_pos (by omega)]
  unfold phantom
  congr 1
  simp only [index]
  omega

def Tail (x : Row) (n : Nat) := ∀ i : Int, i < -939-211*(n:Int) → x i = profile i

private theorem after {x y : Row} {n : Nat} (h : Tail y n)
    (a : LeftEq (Recurrent.turn x) y) : Tail x (n+1) := by
  let j : Int := -1150-211*(n:Int)
  intro i hi
  have f : Routing.Sync.Strip (Routing.Sync.slide profile (marks (index n)).length)
      (Routing.Sync.slide profile (marks (index n)).length)
      (Routing.Sync.slide x (marks (index n)).length) i (j+192) := by
    rw [(tests _).1]
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k hk
    have c := cycle (k+19) (by unfold j at hk;omega)
    have u := (a (k+19) (by unfold j at hk;omega)).trans
      (h (k+19) (by unfold j at hk;omega))
    change run profile 13 (k+19+13-19)=_ at c
    change run x 13 (k+19-6)=_ at u
    rw [show k+19+13-19=k+↑(13:Nat) by omega] at c
    rw [show k+19-6=k+↑(13:Nat) by omega] at u
    exact c.trans u.symm
  have e := Routing.Sync.check (tests _).2 (seen n) (by omega : i≤-1150-211*(n:Int)+↑(0:Nat)) f
  exact (e.same i (by omega)).symm

private theorem slot_tail {b : Bool} {x y : Row} {n : Nat}
    (h : Tail y n) (a : LeftEq x (slot b y)) :
    Tail x (n+3) := by
  have p (q : Bool) : (Dense.cmd (code q)).Safe := Dense.shielded (by decide +revert +kernel)
  have single {q : Bool} {u v : Row} (e : LeftEq u ((Dense.cmd (code q)).load v)) :
      LeftEq (Recurrent.turn u) v := by
    intro i hi
    have z := (readied (p q) e).2 i hi
    change run u 13 (i+13-19)=_ at z
    rw [show i+13-19=i-6 by omega] at z
    exact z
  have f : LeftEq x ((Dense.cmd (code b)).load
      ((Dense.cmd (code false)).load ((Dense.cmd (code false)).load y))) := a
  exact after (after (after h (single (fun _ _ => rfl))) (single (fun _ _ => rfl))) (single f)

theorem tail (w : List Bool) : Tail (load w profile) (3*w.length) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact slot_tail (b:=b) ih (fun _ _ => rfl)

/-- Every safe 19-site command uses the same westward return law. -/
theorem prefix_tail {qs : List Nat} (h : qs.all Dense.safe=true) :
    Tail (Dense.load qs profile) qs.length := by
  induction qs with
  | nil => exact fun _ _ => rfl
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    apply after (ih h.2)
    intro i l
    have a := (ready (Dense.shielded h.1) (Dense.load qs profile)).2 i l
    change run _ 13 (i+13-19)=_ at a
    rw [show i+13-19=i-6 by omega] at a
    exact a

theorem rotations (n : Nat) :
    LeftEq (Dense.load (List.replicate n 140453) profile) profile := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact one ih

/-- The synchronizing tail also allows a fixed, finite termination field. -/
theorem tailFrom {y : Row} (w : List Bool) (h : Tail y 0) :
    Tail (load w y) (3*w.length) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact slot_tail (b:=b) ih (fun _ _ => rfl)

end Rule30.Two.Feedback.Five.Dwell
