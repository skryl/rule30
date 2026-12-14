import Rule30.CompassTriadClosure

/-!
Five successive token tests. One phase follows the parents,
the other their output. The second pass must avoid the mark
as well. This finite calculation applies to all monochrome
productions of size one or two with at least one size two.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

def trial (T : Table) (p q : P) : Nat → Bool
  | 0 => true
  | n+1 =>
    let ok := fun i =>
      let w := child T p i
      !(w.contains 2) && !((out T q w).contains 2) &&
        trial T (p+T.move i) (finish T q w) n
    ok 0 || ok 1

def tiny (d e : Fin 2) (r s : P) (m n : Fin 2) : Table where
  move i := if i=0 then d.succ else e.succ
  rule i := if i=0 then List.replicate (m.val+1) r else List.replicate (n.val+1) s

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
theorem five (d e : Fin 2) (r s : P) (m n : Fin 2) (p q : P) (g : 0<m.val+n.val) :
    trial (tiny d e r s m n) p q 5=false := by
  decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.Triad
