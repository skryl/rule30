import Rule30.CompassBellApertureSevenTwistControl

namespace Rule30.Watched.Control.Seven.Edge.Ripple

def keep : Twist.Command := (false,true)
def index := 58
def invert (x : Nat) := x ^^^ 2^index
def reload : Motion.Program :=
  [.push 30 (Twist.glyph keep),.push 15 brick,.push 15 brick]
def leading (b : Bool) := Twist.prepare b ++ (reload ++ tour 4)
def trailing (b : Bool) := tour (if b then 28 else 32)
def cap (b : Bool) := if b then 8 else 22

abbrev Cases := Twelve.Quarter.Prefix
def walk (c : Nat) (p : Cases) (ops : Motion.Program) :=
  ops.foldl (Motion.grow c) p

def before (b : Bool) := walk (cap b) ⟨38,fleet⟩ (leading b)
def after (b : Bool) : Cases := ⟨(before b).width,(before b).data.map invert⟩

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

/- Each low bit of a guide chooses whether to forget a high cell
after the corresponding pulse. Either choice is sound for arbitrary
continuations. The intermediate sets keep the kernel checks small. -/
private def guided (out : Cases) : Motion.Program → Cases → Nat → Bool
  | [],p,_ => decide (out.width≤p.width) && p.data.all (fun y => out.data.contains (y%2^out.width))
  | op::ops,p,code =>
    decide (0<p.width) && p.data.all op.ok &&
    guided out ops (Motion.grow (if code.testBit 0 then 0 else 1000) p op) (code/2)

def Pass (p q : Cases) (k : Nat) :=
  ∀ {x : Nat},p.has x → Motion.legal (tour k) x=true ∧ q.has (Motion.result (tour k) x)

private theorem sound {p q : Cases} {x c : Nat} {ops : Motion.Program}
    (h : p.has x) (v : guided q ops p c=true) :
    Motion.legal ops x=true ∧ q.has (Motion.result ops x) := by
  induction ops generalizing p x c with
  | nil =>
    simp only [guided,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    have b := v.2 _ h
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ v.1)] at b
    exact ⟨rfl,List.contains_iff_mem.mp b⟩
  | cons op ops ih =>
    simp only [guided,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    have u := v.1.2 _ h
    have b : op.ok x=true := by
      cases op with
      | push => rfl
      | pulse e =>
        rw [Motion.Op.ok,initial x p.width 0 v.1.1]
        exact u
    rw [Motion.legal,b,Bool.true_and,Motion.result]
    exact ih (Motion.grow_ok h _ op) v.2

private theorem confirms {p q : Cases} {k : Nat} (code : Nat)
    (u : guided q (tour k) p code=true) : Pass p q k := fun h => sound h u

private theorem together {p q r : Cases} {k l : Nat}
    (u : Pass p q k) (v : Pass q r l) : Pass p r (k+l) := by
  intro x h
  obtain ⟨a,b⟩ := u h
  obtain ⟨w,t⟩ := v b
  have f : tour (k+l)=tour k++tour l := by
    clear a b w t u v
    induction k with
    | zero => rw [Nat.zero_add];rfl
    | succ k ih => rw [Nat.add_right_comm k 1 l,tour,tour,ih,List.append_assoc]
  obtain ⟨_,_,_,e,z⟩ := Motion.join (tour k) (tour l) alternating x
  rw [f,e,z,a,w]
  exact ⟨rfl,t⟩

private def goal : Cases := ⟨38,fleet⟩

private def cut1 : Cases := ⟨85,[
  0x7a1bfe07473f9aef35de, 0x38a1bfe07473f9aef35de, 0x47a1bfe07473f9aef35de,
  0xada1bfe07473f9aef35de, 0xb8a1bfe07473f9aef35de, 0xc8a1bfe07473f9aef35de,
  0x138a1bfe07473f9aef35de, 0x147a1bfe07473f9aef35de, 0x168a1bfe07473f9aef35de,
  0x188a1bfe07473f9aef35de, 0x1ada1bfe07473f9aef35de, 0x1c8a1bfe07473f9aef35de,
  0x1eda1bfe07473f9aef35de]⟩

private theorem leg1 : Pass (after false) cut1 4 :=
  confirms 0xa002098 (by decide +kernel)

private def cut2 : Cases := ⟨74,[
  0xecdc90d891aef35de, 0x24cdc90d891aef35de, 0x64cdc90d891aef35de, 0xa4cdc90d891aef35de,
  0x182cdc90d891aef35de, 0x1a4cdc90d891aef35de, 0x1e4cdc90d891aef35de, 0x20ecdc90d891aef35de,
  0x262cdc90d891aef35de, 0x264cdc90d891aef35de, 0x2a4cdc90d891aef35de, 0x364cdc90d891aef35de,
  0x3a4cdc90d891aef35de, 0x3e4cdc90d891aef35de]⟩

private theorem leg2 : Pass cut1 cut2 6 :=
  confirms 0x24e02128808 (by decide +kernel)

private def cut3 : Cases := ⟨68,[
  0x1732f769aef35de, 0x131732f769aef35de, 0x181732f769aef35de, 0x231732f769aef35de,
  0x2b1732f769aef35de, 0x381732f769aef35de, 0x4b1732f769aef35de, 0x581732f769aef35de,
  0x5f1732f769aef35de, 0x601732f769aef35de, 0x631732f769aef35de, 0x701732f769aef35de,
  0x731732f769aef35de, 0x801732f769aef35de, 0x931732f769aef35de, 0x981732f769aef35de,
  0xa31732f769aef35de, 0xab1732f769aef35de, 0xb01732f769aef35de, 0xb81732f769aef35de,
  0xc01732f769aef35de, 0xcb1732f769aef35de, 0xd31732f769aef35de, 0xd81732f769aef35de,
  0xdf1732f769aef35de, 0xe01732f769aef35de, 0xe31732f769aef35de, 0xeb1732f769aef35de,
  0xf01732f769aef35de, 0xf31732f769aef35de, 0xf81732f769aef35de]⟩

private theorem leg3 : Pass cut2 cut3 4 :=
  confirms 0x4012890 (by decide +kernel)

private def cut4 : Cases := ⟨55,[
  0x3aa8eb54f35de, 0x1faa8eb54f35de, 0x388a8eb54f35de, 0x427a8eb54f35de, 0x4baa8eb54f35de,
  0x7a7a8eb54f35de]⟩

private theorem leg4 : Pass cut3 cut4 5 :=
  confirms 0x5e6051083 (by decide +kernel)

private def cut5 : Cases := ⟨46,[
  0x15285f865de, 0x45285f865de, 0xa5285f865de, 0xe5285f865de, 0x145285f865de, 0x195285f865de,
  0x1a5285f865de, 0x215285f865de, 0x245285f865de, 0x2a5285f865de, 0x2e5285f865de,
  0x345285f865de, 0x395285f865de, 0x3a5285f865de]⟩

private theorem leg5 : Pass cut4 cut5 7 :=
  confirms 0x41e100000209 (by decide +kernel)

private theorem leg6 : Pass cut5 goal 6 :=
  confirms 0x48004760 (by decide +kernel)

private theorem slow : Pass (after true) goal 28 := by
  have u : Motion.check 10 38 (fleet.contains ·) (tour 28) (after true)=true := by decide +kernel
  intro x h
  obtain ⟨p,q⟩ := Motion.sound h u
  exact ⟨p,List.contains_iff_mem.mp q⟩

private theorem indicator (b : Bool) :
    59≤(before b).width ∧ (before b).data.all (fun z => z.testBit index == b)=true := by
  cases b <;> decide +kernel

theorem checked (b : Bool) :
    59≤(before b).width ∧ (before b).data.all (fun z => z.testBit index == b)=true ∧
    ∀ {x : Nat},(after b).has x →
      Motion.legal (trailing b) x=true ∧ Onward (Motion.result (trailing b) x) := by
  refine ⟨(indicator b).1,(indicator b).2,?_⟩
  cases b
  · exact (together (together (together (together (together leg1 leg2) leg3) leg4) leg5) leg6)
  exact slow

end Rule30.Watched.Control.Seven.Edge.Ripple
