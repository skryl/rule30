import Rule30.LampStopBorrowToggleLink

/-!
Two operations on a stationary bit. The last word of either
operation has one of two effective pressures, encoding the outgoing
value. All four intermediate records use the same absolute sites.
-/
namespace Rule30.LampStop.Borrow.Toggle

def pulse (op s : Bool) (i : Fin 4) : Word :=
  match op,s,i.val with
  | false,false,0 => ⟨0xaaaaa0,0xcee0cee0cee0⟩
  | false,false,1 => ⟨0x8d4db1,0xbbbbbbbbeeef⟩
  | false,false,2 => ⟨0x9faaaa,0xeeeeeeeeeeee⟩
  | false,false,_ => ⟨0xd950cf,0xeeeeeeeeeee3⟩
  | false,true,0 => ⟨0x355ea0,0xeeeeecc0cee0⟩
  | false,true,1 => ⟨0xb83f59,0xeecfeecfeecf⟩
  | false,true,2 => ⟨0x54c8d4,0xcccccccccccc⟩
  | false,true,_ => ⟨0xc15557,0xe3e3e3e3e3e3⟩
  | true,false,0 => ⟨0xaaa165,0xfb00cceeeefb⟩
  | true,false,1 => ⟨0xaa5eb6,0xf8f83ec3303e⟩
  | true,false,2 => ⟨0x8d59f4,0xccfbbb8f8ccc⟩
  | true,false,_ => ⟨0x235557,0xe3e3e3e3e3e3⟩
  | true,true,0 => ⟨0x355565,0x330cf8eeeefb⟩
  | true,true,1 => ⟨0xaab6b6,0xeeeeefb3303e⟩
  | true,true,2 => ⟨0xab4954,0xeeeeeecccccc⟩
  | true,true,_ => ⟨0xd390cf,0xeeeeeeeeeee3⟩

def initial (s : Bool) := pulse false s 3

theorem returns : ∀op s,(pulse op s 3).code=(initial (s ^^ op)).code := by decide +kernel

end Rule30.LampStop.Borrow.Toggle
