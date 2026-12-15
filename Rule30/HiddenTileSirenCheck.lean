import Rule30.HiddenTileCurtainPreview

/-!
A 14-tick repeating field left of an arbitrary eastern continuation.
The last site has thirteen high ticks followed by one low tick.
Nine successive high ticks force its eastern neighbor low in time
for that final tick. Every temporal phase of the western 728-period
contains frequent 010, allowing finite inverse installations.
-/
namespace Rule30.HiddenTile.Siren
open Curtain
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def table : Nat → Nat
  | 0 => 0x1b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b555
  | 1 => 0x125421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32555
  | 2 => 0x1fd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fd55
  | 3 => 0x1015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c8155
  | 4 => 0x183538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c355
  | 5 => 0x465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae9469162655
  | 6 => 0x1edd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dd5
  | 7 => 0x1091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b8254115
  | 8 => 0x19fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d63b5
  | 9 => 0x702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec15625
  | 10 => 0x1c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d5e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a3557d
  | 11 => 0x13ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd151627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b65541
  | 12 => 0x1e3b9335cfb72b89a0af275a6fdfd6730bb0a0d3375a8f6cfb57dedd1d59fd8bff09f984460a355c868bd42dd0c69f12ad10e81b5b57c09de47f8bd0eb2d82de3c383538f36f2b709ede94fa47d639fb2b54835301f08c7889b25d563
  | 13 => 0x11627ee53824ea5f31a8fc53c81015ce9a29b19ee452d84b82541091b157015a009f074eed1b6553ccda166919acf0bea9b98c32525421f11ec05a198ae94691626465e58e48ea49f090f783ec156702ea57c65e8309dac5df2fd1556
  | _ => 0

def word (t : Nat) := table (t%14)
def index (r : Nat) := if r<9 then r else 9+(r-9)%728
def cell (t r : Nat) := (word t).testBit (index r)
def field (t : Nat) : Row := fun i => cell t (87-i).toNat

theorem checks : ∀ t : Fin 14, ∀ i : Fin 737,
    cell (t.val+1) (i.val+1)=localRule (cell t.val (i.val+2))
      (cell t.val (i.val+1)) (cell t.val i.val) := by decide +kernel

theorem boundary : ∀ t : Fin 14, cell t.val 0=decide (t.val<13) ∧
    cell (t.val+1) 0=localRule (cell t.val 1) (cell t.val 0) false := by decide +kernel

theorem low : ∀ t : Fin 14, ¬∀ i : Fin 22,
    field t.val (-21+↑i.val)=Curtain.mark.testBit (149+i.val) := by decide +kernel

theorem pulse : ∀ i : Fin 13,
    field 12 (-12+↑i.val)=Pace.mark.testBit i.val := by decide +kernel

def anchor (t r : Nat) :=
  cell t r=false ∧ cell t (r+1)=true ∧ cell t (r+2)=false

instance (t r : Nat) : Decidable (anchor t r) := by unfold anchor;infer_instance

theorem anchors : ∀ t : Fin 14, ∀ i : Fin 26, ¬∀ d : Fin 32,
    ¬anchor t.val (9+28*i.val+d.val) := by decide +kernel

end Rule30.HiddenTile.Siren
