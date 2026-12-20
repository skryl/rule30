import Rule30.BobbinLogicReturnBroadcastNext

/-! One finite input per event. The execution sorts the payload
bits by deadline, writes that binary number and releases the
program chosen by the latest sender. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
set_option Elab.async false

def time (e : Event) := 29*(e.date+1)

variable {x : Nat} {xs ys : List Event} {e : Event} {u : Tape}

theorem order (o : ordered (e::ys)) (a : xs.Perm (e::ys)) (g : ready ys.length x xs u) :
    Released ((e::ys).foldl write x) (endEvent e ys).code
      (turns ⟨4,u⟩ (time (endEvent e ys))) := by
  generalize l : ys.length=n at *
  induction n generalizing ys e xs x u with
  | zero =>
    have y : ys=[] := List.eq_nil_of_length_eq_zero l
    subst ys
    rw [List.perm_singleton.mp a] at g
    exact finish g
  | succ n ih =>
    cases ys with
    | nil => contradiction
    | cons z ys =>
    have sl := Nat.succ.inj l
    have p : pending (e.date+1) (z::ys) := (List.pairwise_cons.mp o).1
    have r := sortedEarlier (List.pairwise_cons.mp o).2 p
    rw [List.map_cons] at r
    obtain ⟨zs,v,b,h,m⟩ := again o a g
    rw [List.map_cons] at b
    have bound := p (endEvent z ys) (List.getLast_mem _)
    have f : endEvent e (z::ys)=endEvent z ys := rfl
    have t : time (endEvent e (z::ys)) =
        29*(e.date+1)+time (earlier (e.date+1) (endEvent z ys)) := by
      rw [f,time,time]
      change 29*((endEvent z ys).date+1)=29*(e.date+1)+29*((endEvent z ys).date-(e.date+1)+1)
      omega
    have k := ih r b (x:=write x e) (u:=v) (by rw [List.length_map,sl]) m
    rw [endShift,List.foldl_cons,List.foldl_map] at k
    rw [t,turns.add,h,f]
    exact k

/-- This installer uses the number of timers but no order tests
or comparisons between private deadlines. -/
def load (xs : List Event) := (xs.map (putEvent (xs.length-1))).flatten
def literal (xs : List Event) := Energy.literal 4 (load xs)

theorem loadNext (o : ordered (e::ys)) (a : xs.Perm (e::ys)) :
    Released ((e::ys).foldl write 0) (endEvent e ys).code
      (turns (scan 0 (literal xs)) (time (endEvent e ys))) := by
  rw [literal,Energy.install]
  apply order o a
  rw [load,a.length_eq,List.length_cons,Nat.add_sub_cancel]
  exact Mix.initial _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
