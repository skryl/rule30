import Rule30.QuickLibrarySteerDuetTie
import Rule30.QuickLibrarySteerBack

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! An 81-tick step for a live westbound bit. All four
unary Boolean functions have the same displacement and duration.
A second encoding of clear admits a one-cell load instruction. -/

inductive Op where
  | clear | keep | toggle | set | erase
  deriving DecidableEq, Repr

def Op.word : Op → Nat
  | .clear => 0x30
  | .keep => 0x38
  | .toggle => 0x3e
  | .set => 0x78
  | .erase => 0x7a

def Op.act (o : Op) (s : Bool) : Bool :=
  match o with
  | .clear | .erase => false
  | .keep => s
  | .toggle => !s
  | .set => true

def times : Op → Bool → List Nat
  | .clear,false => [0,18,33,45,58,68,81]
  | .clear,true => [0,13,22,30,49,81]
  | .keep,false => [0,12,29,44,56,67,81]
  | .keep,true => [0,9,19,31,45,58,81]
  | .toggle,false => [0,12,25,34,47,57,68,81]
  | .toggle,true => [0,13,29,47,60,76,81]
  | .set,false => [0,7,14,28,41,49,57,68,81]
  | .set,true => [0,11,24,36,47,58,81]
  | .erase,false => [0,13,26,39,51,64,81]
  | .erase,true => [0,11,23,35,58,81]

def count : Op → Bool → Nat
  | .clear,false => 6
  | .clear,true => 5
  | .keep,false => 6
  | .keep,true => 6
  | .toggle,false => 7
  | .toggle,true => 6
  | .set,false => 8
  | .set,true => 6
  | .erase,false => 6
  | .erase,true => 5

def nodes : Op → Bool → Nat → Nat × List Nat
  | .clear,false,0 => (175,[0x40c19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .clear,false,1 => (147,[0x4f3b9c97e473f81f4e0610b9859cc76673b49])
  | .clear,false,2 => (126,[0xb9d99ced277392fc8e7f03e9c0c2173])
  | .clear,false,3 => (111,[0x2bb5ce4bf239fc0fa703085cc2ce])
  | .clear,false,4 => (94,[0x1685c0c21730b398ecce7693])
  | .clear,false,5 => (83,[0x2309fc0fa703085cc2ce6,
      0x7309fc0fa703085cc2ce6])
  | .clear,false,6 => (64,[0x830b398ecce7693b])
  | .clear,true,0 => (182,[0x1830c19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .clear,true,1 => (165,[0xa948392fc8e7f03e9c0c21730b398ecce7693b9c9])
  | .clear,true,2 => (156,[0x8d668cc76673b49dce4bf239fc0fa703085cc2c])
  | .clear,true,3 => (148,[0x642edb9cfe07d381842e616731d99ced27739])
  | .clear,true,4 => (119,[0x510be3e3b339da4ee725f91cfe07d3])
  | .clear,true,5 => (64,[0x830b398ecce7693b])
  | .keep,false,0 => (175,[0x40e19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .keep,false,1 => (159,[0x1b6ced277392fc8e7f03e9c0c21730b398ecce76])
  | .keep,false,2 => (134,[0x262e725f91cfe07d381842e616731d99ce])
  | .keep,false,3 => (113,[0x1a76673b49dce4bf239fc0fa70308])
  | .keep,false,4 => (98,[0x14d7392fc8e7f03e9c0c21730])
  | .keep,false,5 => (85,[0x888e4bf239fc0fa703085,
      0x1c88e4bf239fc0fa703085])
  | .keep,false,6 => (64,[0x830b398ecce7693b])
  | .keep,true,0 => (182,[0x1830e19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .keep,true,1 => (171,[0x3055c47d381842e616731d99ced277392fc8e7f03e9,
      0x7055c47d381842e616731d99ced277392fc8e7f03e9])
  | .keep,true,2 => (159,[0x3a08de473f81f4e0610b9859cc76673b49dce4bf,
      0x5a08de473f81f4e0610b9859cc76673b49dce4bf])
  | .keep,true,3 => (144,[0x77deed381842e616731d99ced277392fc8e7,
      0x97deed381842e616731d99ced277392fc8e7])
  | .keep,true,4 => (125,[0x349b29dce4bf239fc0fa703085cc2ce,
      0xb49b29dce4bf239fc0fa703085cc2ce,
      0x1b49b29dce4bf239fc0fa703085cc2ce])
  | .keep,true,5 => (108,[0x64743e9c0c21730b398ecce7693,
      0xe8743e9c0c21730b398ecce7693])
  | .keep,true,6 => (71,[0x30630b398ecce7693b])
  | .toggle,false,0 => (175,[0x40f99cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .toggle,false,1 => (159,[0x256ced277392fc8e7f03e9c0c21730b398ecce76])
  | .toggle,false,2 => (142,[0x1affc0fa703085cc2ce63b339da4ee725f91])
  | .toggle,false,3 => (133,[0x720d277392fc8e7f03e9c0c21730b398e,
      0x1a20d277392fc8e7f03e9c0c21730b398e])
  | .toggle,false,4 => (115,[0xb88fa703085cc2ce63b339da4ee7])
  | .toggle,false,5 => (104,[0x11bc8e7f03e9c0c21730b398ec,
      0x79bc8e7f03e9c0c21730b398ec,
      0x91bc8e7f03e9c0c21730b398ec])
  | .toggle,false,6 => (89,[0x26639fc0fa703085cc2ce6,
      0xa6639fc0fa703085cc2ce6])
  | .toggle,false,7 => (71,[0x30630b398ecce7693b])
  | .toggle,true,0 => (182,[0x1830f99cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .toggle,true,1 => (164,[0xa49392fc8e7f03e9c0c21730b398ecce7693b9c9])
  | .toggle,true,2 => (140,[0x4a62e725f91cfe07d381842e616731d99ce])
  | .toggle,true,3 => (112,[0x5a0fa703085cc2ce63b339da4ee7])
  | .toggle,true,4 => (94,[0x978ecce7693b9c97e473f81])
  | .toggle,true,5 => (70,[0x14b31d99ced277392f])
  | .toggle,true,6 => (64,[0x830b398ecce7693b])
  | .set,false,0 => (175,[0x41e19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .set,false,1 => (166,[0xd94ee725f91cfe07d381842e616731d99ced2773])
  | .set,false,2 => (157,[0x17e7f03e9c0c21730b398ecce7693b9c97e473f,
      0x117e7f03e9c0c21730b398ecce7693b9c97e473f])
  | .set,false,3 => (138,[0x130339da4ee725f91cfe07d381842e61673,
      0x230339da4ee725f91cfe07d381842e61673])
  | .set,false,4 => (121,[0x13fd3f81f4e0610b9859cc76673b49d])
  | .set,false,5 => (111,[0x351663b339da4ee725f91cfe07d3])
  | .set,false,6 => (104,[0x11bc8e7f03e9c0c21730b398ec,
      0x79bc8e7f03e9c0c21730b398ec,
      0x91bc8e7f03e9c0c21730b398ec])
  | .set,false,7 => (89,[0x26639fc0fa703085cc2ce6,
      0xa6639fc0fa703085cc2ce6])
  | .set,false,8 => (71,[0x30630b398ecce7693b])
  | .set,true,0 => (182,[0x1831e19cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .set,true,1 => (168,[0x9bba8b31d99ced277392fc8e7f03e9c0c21730b398])
  | .set,true,2 => (150,[0x28d324bf239fc0fa703085cc2ce63b339da4ee])
  | .set,true,3 => (135,[0x5046d03e9c0c21730b398ecce7693b9c97])
  | .set,true,4 => (122,[0xe8b88fa703085cc2ce63b339da4ee7])
  | .set,true,5 => (108,[0xadd43e9c0c21730b398ecce7693])
  | .set,true,6 => (71,[0x30630b398ecce7693b])
  | .erase,false,0 => (175,[0x41e99cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .erase,false,1 => (157,[0xcc392fc8e7f03e9c0c21730b398ecce7693b9c9])
  | .erase,false,2 => (139,[0x1c83085cc2ce63b339da4ee725f91cfe07d])
  | .erase,false,3 => (122,[0x14a47693b9c97e473f81f4e0610b985])
  | .erase,false,4 => (107,[0x19595f91cfe07d381842e616731])
  | .erase,false,5 => (90,[0x2061d0b9859cc76673b49dc,
      0x3061d0b9859cc76673b49dc])
  | .erase,false,6 => (64,[0x830b398ecce7693b])
  | .erase,true,0 => (182,[0x1831e99cc76673b49dce4bf239fc0fa703085cc2ce63b3])
  | .erase,true,1 => (169,[0x92ef4b31d99ced277392fc8e7f03e9c0c21730b398,
      0x192ef4b31d99ced277392fc8e7f03e9c0c21730b398])
  | .erase,true,2 => (153,[0xb867bb49dce4bf239fc0fa703085cc2ce63b33,
      0x1f867bb49dce4bf239fc0fa703085cc2ce63b33])
  | .erase,true,3 => (138,[0xed434fc8e7f03e9c0c21730b398ecce769,
      0x1fd434fc8e7f03e9c0c21730b398ecce769,
      0x2ed434fc8e7f03e9c0c21730b398ecce769])
  | .erase,true,4 => (101,[0x1c5685c0c21730b398ecce7693])
  | .erase,true,5 => (64,[0x830b398ecce7693b])
  | _,_,_ => (0,[])

def start (o : Op) (s : Bool) (i : Nat) := ((times o s)[i]?).getD 0
def initial (o : Op) (s : Bool) := (nodes o s 0).2.headD 0
def finalCode (o : Op) (s : Bool) := (nodes o s (count o s)).2.headD 0

def valid (o : Op) (s : Bool) (i : Nat) :=
  let c := nodes o s i
  let d := nodes o s (i+1)
  let t := start o s (i+1)-start o s i
  decide (start o s i<start o s (i+1)) &&
    c.2.all (fun a => Cone.anyOf c.1 a t d.1 d.2)

set_option maxHeartbeats 28000000 in
theorem check (o : Op) (s : Bool) : ∀i : Fin (count o s),valid o s i.val=true := by
  cases o <;> cases s <;> decide +kernel

end Rule30.Quick.Seven.Library.Steer.Switch
