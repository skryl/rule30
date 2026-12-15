import Rule30.WatchHeadCanalCounterpointScript

/-! Two independently writable input bits. No setting depends on
the running time. The replays use the same fixed lower field. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

def code (a b : Bool) := 0xd806e ||| (a.toNat<<<13) ||| (b.toNat<<<11)

private def base : Nat :=
  0x1d3456dd3526e375cea18f1fc0877fee806eae118fdcc88fe5b75a742e447910783f31338cfb74f9c34dd98f1898b34675ca000014aba775744f46ca9be8297e44f177dc4dfaca23763ec1a5f3ead2791f5c771d8c83b79eff260b9d91821838959f1f88d2a714edc43555f054e4b687cc8e4b9493de5cc8dcac43c29517e1071302122cd83ec87daa4c8c420e4226ef13489698e6fd02f19470b829b7ce7f5163125a5a8b5bc90ab8137b4ddd961bdd536c6c3e0b4d0492cb7d71c2f4a740f679b8c8fc969637383f75dcfbb3e939a8444aa3d322c0b5bf10992e38575919f0a1a84048e40bba589e6f6a5a16d33f86657ed867abf93a2778fb67215578ba4b3e2058e34b35b4e579ea3d2a5f323d6010cd7a4f1a4149c4e91614bf2b3247a7f1558a3e886b0c7b7aad795d113b1d158e0042104e03c9b51db751bd4c59716afa3f349c7b72e0b1abf96f5751ade81f3fa13639e0504dc638dcf46d93f7666039c02b4f1e3971541ac28b873936acca1a855a7b84a5b09fcc695f8145a9ca1b574edc6c0e2373f95e5c41959fa662d8d53f738702a0e2785cfbc515082a463b337b3077cb87aedb6dfa4546142a2e03e2d08d20e6b7a2d6de4636116a67b69639e67dc78907d71b1f847734a8fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c

def seed (a b : Bool) := base ||| (code a b <<<3917)
def board (n : Nat) (a b : Bool) := lay (site n) 0 (seed a b)

def early (u : Nat) : List Stage :=
  [⟨6,[(3934,u.testBit 1)]⟩,⟨36,[(3969,u.testBit 0)]⟩]

def late (u : Nat) : List Stage :=
  [⟨82,[(4010,u.testBit 8),(4009,u.testBit 7),(4002,u.testBit 6)]⟩,
   ⟨12,[(4021,u.testBit 5),(4014,u.testBit 4)]⟩,⟨24,[(4038,u.testBit 3)]⟩,
   ⟨336,[(4373,u.testBit 2),(4371,u.testBit 1)]⟩,⟨96,[(4467,u.testBit 0)]⟩]

def firstCase (u : Nat) : Result :=
  match u with
  | 0 => ⟨false,93,610⟩
  | 1 => ⟨false,93,831⟩
  | 2 => ⟨false,92,765⟩
  | _ => ⟨true,90,1710⟩

private def bounds : List (Nat × Nat) :=
  [(95,26),(95,26),(94,233),(94,220),(95,104),(95,104),(94,194),(94,194),
    (94,12),(94,12),(94,272),(106,89),(94,12),(94,12),(95,65),(95,312),
    (94,324),(94,298),(95,26),(95,26),(94,12),(94,12),(94,298),(94,402),
    (95,39),(95,39),(95,286),(95,273),(95,26),(95,26),(95,39),(95,39),
    (94,402),(94,402),(94,324),(94,324),(95,117),(95,117),(95,156),(95,507),
    (94,12),(94,12),(95,26),(95,26),(94,12),(94,12),(95,26),(95,26),
    (94,207),(94,207),(93,635),(94,571),(95,52),(95,52),(94,181),(94,207),
    (95,208),(95,364),(95,39),(95,39),(94,181),(94,181),(95,52),(95,52)]

private def openEnd : List (Nat × Nat) :=
  [(106,89),(106,89),(108,195),(108,102),(105,218),(105,218),(105,257),(105,257)]

def secondCase (u : Nat) : Result :=
  let z := if u/8==11 then openEnd[u%8]?.getD (0,0) else bounds[u/8]?.getD (0,0)
  ⟨u==91,z.1,z.2⟩

def routine (a b : Bool) : List Stage :=
  if a=b then [] else if a then late 91 else early 3

def outcome (a b : Bool) : Result :=
  match a,b with
  | false,false => ⟨false,93,600⟩
  | false,true => firstCase 3
  | true,false => secondCase 91
  | true,true => ⟨false,92,937⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
