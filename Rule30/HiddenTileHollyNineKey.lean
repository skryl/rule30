import Rule30.HiddenTileHollyNineExample

/-! Equal-length transpositions and ordered merges on all nine phases.
Each uses only instructions that cannot touch the alarm sensor. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

abbrev Mapping := Phase → Phase

def mix (a b : Phase) (collapse : Bool) : Mapping := fun i =>
  if i=a then b else if i=b ∧ !collapse then a else i

def quiet (w : List Nat) := w.all fun k => decide (cost (opcode k).pre<5)

def decode : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n => n%10::decode k (n/10)

def table : List Nat := [
  0x3ba09662,0xa58e18752,0x3b9c88e1,0xa590f12fb,0xa58d4c564,0xa58e14f29,0x3b9de89b,0x4e3b90b97,0xa58e7054a,
  0xa58e18752,0x3ba09662,0x7c2e16821,0xa58f0bb02,0x3427da510,0xa58f51e21,0xa58d62101,0xa58f9ae93,0x7af00ec32,
  0x3b9c88e1,0x7c2e16821,0x3ba09662,0xa59041384,0x4e3b74d7e,0x4e3bf677c,0xa58e9a958,0xa58d5e155,0xa58e8ba4c,
  0xa590f12fb,0xa58f0bb02,0xa59041384,0x3ba09662,0xa58f31f3d,0x7c2e903d4,0xa58e100f4,0xa59056a79,0xa58d66fe8,
  0xa58d4c564,0x3427da510,0x4e3b74d7e,0xa58f31f3d,0x3ba09662,0xa58e71910,0xa58fa8e44,0xa5951dca4,0xa58f8098f,
  0xa58e14f29,0xa58f51e21,0x4e3bf677c,0x7c2e903d4,0xa58e71910,0x3ba09662,0xa58f4a470,0x737c1546d,0x2cb482ec3,
  0x3b9de89b,0xa58d62101,0xa58e9a958,0xa58e100f4,0xa58fa8e44,0xa58f4a470,0x3ba09662,0xa58e4040a,0x12dc067940,
  0x4e3b90b97,0xa58f9ae93,0xa58d5e155,0xa59056a79,0xa5951dca4,0x737c1546d,0xa58e4040a,0x3ba09662,0xa59560334,
  0xa58e7054a,0x7af00ec32,0xa58e8ba4c,0xa58d66fe8,0xa58f8098f,0x2cb482ec3,0x12dc067940,0xa59560334,0x3ba09662,
  0x3ba09662,0x125ca669,0x259502d57,0xf058fd68,0xa14f658a4,0x11e5e4eca,0x2de6a9e03,0x307b5e942,0x10dc1e40,
  0x7f715a320,0x3ba09662,0x1eb13181c,0x550ca243e,0x520056ed0,0x1396ba25bd,0x739015f3e,0x9691db5b0,0xb4510aa4b,
  0x9c87bd708,0x909706ae3,0x3ba09662,0x14b1ad302c,0x1e8d3d42d,0x8e9ee90c2,0x1e8f5771c,0xcac8f6d4,0x8032da3a7,
  0x9bd2ba5ea,0x708c90285,0x12b4bf8bfd,0x3ba09662,0x449659116,0x1e4c199fa,0x4b6177722,0x57414d9d6,0x12a7aa3431,
  0x3390ea6dc,0x9db148df6,0x308ad0d94,0x2a1ac64f0,0x3ba09662,0x2d3381ac9,0x444cb9e66,0x438907881,0x4c7d057c,
  0x2d800bbc9,0x258d616ae,0x3140df360,0xf50e6eda,0x99effaba2,0x3ba09662,0x9927e7a21,0x9c05f0cac,0x131e272b73,
  0x7c7651ffe,0xa3fddb8d6,0x6fc587ebd,0x9020cb06,0xba293190,0x9814318d8,0x3ba09662,0x768e13f93,0x11f6de927,
  0x9522517e0,0x8ddfe3ace,0x4f661b728,0xb4428dc6a,0x59d12723c,0x10682323c,0x715d217b0,0x3ba09662,0x8d9a5d11b,
  0x4b09843c6,0x750541ddc,0x96324d65c,0x3573aa571,0x2a67d495f,0x7afa92175,0x74be4e7c2,0x9e2202256,0x3ba09662]

def key (a b : Phase) (c : Bool) :=
  decode 11 table[81*c.toNat+9*a.val+b.val]!

theorem seq (xs ys : List Nat) (i : Phase) : exec (xs++ys) i=exec ys (exec xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,exec,exec,ih]

set_option Elab.async false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7000

theorem key.size (a b : Phase) (c : Bool) : (key a b c).length=11 := by
  decide +revert +kernel

theorem key.quiet (a b : Phase) (c : Bool) : Nine.quiet (key a b c)=true := by
  decide +revert +kernel

private theorem act0 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 0 b c) i=mix 0 b c i := by decide +revert +kernel

private theorem act1 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 1 b c) i=mix 1 b c i := by decide +revert +kernel

private theorem act2 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 2 b c) i=mix 2 b c i := by decide +revert +kernel

private theorem act3 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 3 b c) i=mix 3 b c i := by decide +revert +kernel

private theorem act4 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 4 b c) i=mix 4 b c i := by decide +revert +kernel

private theorem act5 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 5 b c) i=mix 5 b c i := by decide +revert +kernel

private theorem act6 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 6 b c) i=mix 6 b c i := by decide +revert +kernel

private theorem act7 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 7 b c) i=mix 7 b c i := by decide +revert +kernel

private theorem act8 (b : Phase) (c : Bool) (i : Phase) :
    exec (key 8 b c) i=mix 8 b c i := by decide +revert +kernel

theorem key.act (a b : Phase) (c : Bool) (i : Phase) :
    exec (key a b c) i=mix a b c i := by
  have h : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide +revert +kernel
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact act0 b c i
  · exact act1 b c i
  · exact act2 b c i
  · exact act3 b c i
  · exact act4 b c i
  · exact act5 b c i
  · exact act6 b c i
  · exact act7 b c i
  · exact act8 b c i

end Rule30.HiddenTile.Holly.Home.Nine
