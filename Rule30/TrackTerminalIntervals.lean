import Rule30.TrackTerminal

/-! The two empty markers do more than count a distance. Read at
the pop level, the complete intervening answers reproduce exactly
the new queue from the earlier write, in order. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open CTS (Program Config)
set_option Elab.async false

variable {p : Program} {c : Config p} {n : Nat}

theorem first_write (v : View)
    (b : ∀j, j<n → written (iterateSource CTS.next c j)=[])
    (d : written (iterateSource CTS.next c n)≠[]) :
    trace v c (n+1)=digits v c.tape++mark v := by
  induction n generalizing c with
  | zero =>
    have e : written c≠[] := d
    rw [trace,trace,List.append_nil,portion,if_neg e]
  | succ n ih =>
    have e : written c=[] := b 0 (Nat.succ_pos _)
    have u := ih (c:=CTS.next c) (fun j l=>b (j+1) (by omega)) d
    rw [trace,portion,if_pos e,u,shifted,e,List.append_nil,←List.append_assoc]
    rw [digits,digits,←List.flatMap_append,List.take_append_drop]
    rfl

theorem between (v : View) (a : written c≠[])
    (b : ∀j, j<n → written (iterateSource CTS.next (CTS.next c) j)=[])
    (d : written (iterateSource CTS.next (CTS.next c) n)≠[]) :
    trace v c (n+2)=digits v c.tape++mark v++digits v (CTS.next c).tape++mark v := by
  rw [trace,portion,if_neg a,first_write v b d,List.append_assoc _ (digits v (CTS.next c).tape)]

end Rule30.TrackTerminal
