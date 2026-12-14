import Rule30.ForwardSwitch

/-!
A six-tick write to B or C followed by a twenty-tick write to D or E.
The second address is the first written value. At tick 26 the new E
is exactly 400 rays behind the moving front. The 400 leading bits and
the 64 low rays are the same on every input.
-/
namespace Rule30.ForwardBroadcast
set_option exponentiation.threshold 500
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge flipSite)

def put (f w : Nat) : Tape := fun i =>
  if i≤f then w.testBit (f-i) else false

/-- Inputs A, B and C are specified at tick zero. D and E are
specified at tick six, at the start of the second operation. -/
def code (v : Frame) : Nat :=
  match v.raw.index.val, v.e with
  | 0,false => 0x24c94b62684d8b11613f9f55e072908065f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 0,true => 0x24c94b63d4ad61c9fc83496e2b0fb0cfc0178eda8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 1,false => 0x24c94b60c00f767591b354a4b629908065f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 1,true => 0x24c94b613b838e637b742116fa7ec488162d91b6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 2,false => 0x24c94b67a3ef5940eb30e6a0ea7ec488162d91b6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 2,true => 0x24c94b669b53f9db1b5934a4b629908065f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 3,false => 0x24c94b658b5ea235bbae569214f4d06dcbdc1123c1aa8f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 3,true => 0x24c94b64e01f1d3d42a741c7f7200b95c8081a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 4,false => 0x24c94b68c69bfaaa8a9b0cc870d50de97e981a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 4,true => 0x24c94b693a1d6d3c32470a25e2a360667497afb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 5,false => 0x24c94b6af4d4cb813796b148146360667497afb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 5,true => 0x24c94b6b4c398cd4b5fd957a1ccf37041ffa0ced90aa8f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 6,false => 0x24c94b6d82ccbb062a01c02ba326c488162d91b6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 6,true => 0x24c94b6c794d4e82bc8694f1a58217da1deb5057bd2f586cdcbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 7,false => 0x24c94b6f645045e9969527a1d5444b3fa5f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 7,true => 0x24c94b6ef475abbdc678cc4dcd7896fa6fe056da8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 8,false => 0x24c94b72828d2601566fd65c8ee8d85e39206fb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 8,true => 0x24c94b739ba4ce6d1dcef01297c5ae3a1deb5057bd2f586cdcbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 9,false => 0x24c94b717f6ef5eefb5934a4b629908065f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 9,true => 0x24c94b7040b2780371e40b0922a360667497afb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 10,false => 0x24c94b756b85ae8b4970955459827a0a6fe056da8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 10,true => 0x24c94b745e99cff791c8f4bc85af6405c8081a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 11,false => 0x24c94b76a47e75bd93717581c5b785e97e981a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 11,true => 0x24c94b77c8418de3c8849d6cf101c488162d91b6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 12,false => 0x24c94b7a906901153334574573661264014ee78fbd2f586cdcbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 12,true => 0x24c94b7bae7a2b036703937db3307a027497afb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 13,false => 0x24c94b786ca3453976ab235459827a0a6fe056da8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 13,true => 0x24c94b79350cd28aae3f0d7b63444b3fa5f3ea1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 14,false => 0x24c94b7ce2c7cdc3354c29dce6da38197e981a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | 14,true => 0x24c94b7d6d518cdc7b7d1a0bf7200b95c8081a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | _,false => 0x24c94b7eab04c58644e748fdb3307a027497afb6fdc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | _,true => 0x24c94b7f0b3ccd0b6157efd1386f6405c8081a1b5a141ec23cbe2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13

def seed (v : Frame) := put 416 (code v)

def written (v : Frame) : Frame :=
  let q := v.raw.a
  let r := v.data.toggle q
  ⟨⟨!q,r.left,r.right,v.raw.d⟩,v.e⟩

def payload (v : Frame) := (written v).data.get v.raw.a

def output (v : Frame) : Frame :=
  ⟨⟨v.raw.a,!v.raw.b,v.raw.b ^^ v.raw.c,v.raw.d ^^ !payload v⟩,v.e ^^ payload v⟩

def message (v : Frame) := (output v).e

/-- Shown front first. The middle five bits are in E, D, C, B, A
order from the high ray back toward ray zero. -/
def packet (v : Frame) : Nat :=
  (ForwardReach.origin &&& (2^400-1)) ||| (v.e.toNat <<< 400) |||
  (v.raw.index.val <<< 401) ||| (0x1067947 <<< 405)

def send (v : Frame) := put 468 (packet v)

def Good (v : Frame) :=
  code v<2^417 ∧ (code v).testBit 0=true ∧
  (code v >>> 353)=0x1264a5b ∧
  (frame (seed v) 63).low=v.low ∧
  frame (put 428 (flow (code v) 6)) 63=written v ∧
  flow (code v) 26=packet (output v)

theorem good (v : Frame) : Good v := by
  have h : ∀ j : Fin 16, ∀ e : Bool, Good ⟨bits j.val,e⟩ := by
    unfold Good
    decide +kernel
  obtain ⟨u,e⟩ := v
  simpa only [decode] using h u.index e

theorem put_leads (f w : Nat) (e : w<2^(f+1)) : Leading (put f w) f w := by
  intro i _
  by_cases l : i≤f
  · rw [behind,if_pos l,put,if_pos (by omega),show f-(f-i)=i by omega]
  have b : 2^(f+1)≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [behind,if_neg l,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e b)]

theorem seed_edge (v : Frame) : Edge (seed v) 416 := by
  refine ⟨(good v).2.1,?_⟩
  intro i t
  rw [seed,put,if_neg (by omega)]

theorem seed_steps (v : Frame) (t : Nat) (e : t≤26) :
    steps (seed v) t=put (416+2*t) (flow (code v) t) := by
  have a := (put_leads _ _ (good v).1).travel (seed_edge v) t
  funext i
  rw [put]
  split
  · rw [←a.bit _ (by unfold depth;omega) (by omega),
      show 416+2*t-(416+2*t-i)=i by omega]
    rfl
  exact ((seed_edge v).march t).after _ (by omega)

theorem launch (v : Frame) : steps (seed v) 26=send (output v) := by
  rw [seed_steps _ _ (by decide),(good v).2.2.2.2.2]
  rfl

theorem seed_low (u v : Frame) : Through (seed u) (seed v) 63 := by
  have a := (good u).2.2.1.trans (good v).2.2.1.symm
  intro i t
  have b := congrArg (fun n : Nat => n.testBit (63-i)) a
  simp only [Nat.testBit_shiftRight] at b
  rw [seed,seed,put,put,if_pos (by omega),if_pos (by omega),show 416-i=353+(63-i) by omega]
  exact b

theorem packet_read (v : Frame) : frame (send v) 63=v := by
  have h : ∀ j : Fin 16, ∀ e : Bool,
      let w : Frame := ⟨bits j.val,e⟩
      frame (send w) 63=w := by decide +kernel
  obtain ⟨u,e⟩ := v
  simpa only [decode] using h u.index e

theorem seed_write (v : Frame) : frame (steps (seed v) 6) 63=written v := by
  rw [seed_steps _ _ (by decide)]
  exact (good v).2.2.2.2.1

theorem seed_output (v : Frame) : frame (steps (seed v) 26) 63=output v := by
  rw [launch,packet_read]

theorem selected (v : Frame) :
    payload v=(!v.data.get v.raw.a) ∧
    (written v).data.get (!v.raw.a)=v.data.get (!v.raw.a) ∧
    (output v).targets=(written v).targets.toggle (!payload v) := by
  refine ⟨(Pair.write _ _).1,(Pair.write _ _).2,?_⟩
  simp [output,Frame.targets,Pair.toggle,written]

def recover (w : Frame) : Frame :=
  let q := !w.raw.a
  let r := w.data.toggle q
  ⟨⟨q,r.left,r.right,w.raw.d⟩,w.e⟩

theorem recover_ok (w : Frame) : written (recover w)=w := by
  have h : ∀ j : Fin 16, ∀ e : Bool,
      let u : Frame := ⟨bits j.val,e⟩
      written (recover u)=u := by decide +kernel
  obtain ⟨u,e⟩ := w
  simpa only [decode] using h u.index e

/-- Any one of the 32 raw settings can replace the five data bits at
the first write without affecting the second gate's truth table. -/
theorem second {x : Tape} {v : Frame} (h : Through x (steps (seed v) 6) 63) :
    let w := frame x 63
    (frame (steps x 20) 63).targets=w.targets.toggle (!(w.data.get (!w.raw.a))) := by
  let w := frame x 63
  let u := recover w
  have a : frame (steps (seed u) 6) 63=w := (seed_write _).trans (recover_ok _)
  have b : Through x (steps (seed u) 6) 68 := by
    intro i t
    by_cases l : i≤63
    · exact (h i l).trans ((seed_low v u).time 6 i l)
    rcases (show i=64 ∨ i=65 ∨ i=66 ∨ i=67 ∨ i=68 by omega) with c|c|c|c|c <;> subst i
    · exact congrArg (fun z : Frame => z.raw.a) a.symm
    · exact congrArg (fun z : Frame => z.raw.b) a.symm
    · exact congrArg (fun z : Frame => z.raw.c) a.symm
    · exact congrArg (fun z : Frame => z.raw.d) a.symm
    exact congrArg Frame.e a.symm
  have g : frame (steps x 20) 63=output u := by
    rw [frame_same (d:=63) (b.time 20),←steps_add]
    exact seed_output _
  change _=w.targets.toggle (!(w.data.get (!w.raw.a)))
  rw [g,(selected u).2.2,payload,show written u=w from recover_ok w]
  rfl

end Rule30.ForwardBroadcast
