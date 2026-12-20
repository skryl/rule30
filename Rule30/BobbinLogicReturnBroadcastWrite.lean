import Rule30.BobbinLogicReturnBroadcastTimer

/-! A single event advances all timers, doubles every gap of
stored ones and writes one bit. The final event additionally
prints its continuation among those ones. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
open Drift (Sends)
open Reel (ticks ticks_add)
set_option Elab.async false

def write (x : Nat) (e : Event) := 2*x+e.bit.toNat

def Released (x : Nat) (w : Tape) (s : State) :=
  ∃i j,x=i+j ∧ s=⟨4,ticks 1 i++w++ticks 1 j⟩

variable {k x : Nat} {ls rs : List Event} {e : Event} {u : Tape}

theorem active (k : Nat) (e : Event) (h : e.date=0) :
    Sends (wave .east) (putEvent k e) (wave .west)
      ((if k=0 then e.code else [])++ticks 1 e.bit.toNat) := by
  rw [putEvent,h,timer]
  exact Race.Merge.active _

theorem writeOne (g : ready (k+1) x (ls++e::rs) u) (a : pending 1 (ls++rs)) (z : e.date=0) :
    ∃v,turns ⟨4,u⟩ 29=⟨4,v⟩ ∧ ready k (write x e) ((ls++rs).map (earlier 1)) v := by
  rw [ready,List.map_append,List.map_cons] at g
  obtain ⟨i,j,l,r,rfl,rfl,m,n⟩ := g.split
  have b : ready (k+1) i ls l := m
  have c : ready (k+1) j rs r := n
  obtain ⟨v,h,d⟩ := b.pass (fun e f => a e (List.mem_append_left _ f)) .east
  obtain ⟨w,t,f⟩ := c.pass (fun e g => a e (List.mem_append_right _ g)) .west
  have o := active (k+1) e z
  rw [if_neg (Nat.succ_ne_zero k),List.nil_append] at o
  refine ⟨_,Race.Merge.complete ((h.join o).join t),?_⟩
  have p := (Mix.join (Mix.join d (.bare e.bit.toNat)) f)
  simp only [List.append_nil,scale,rest,Nat.add_sub_cancel] at p
  rw [ready,List.map_append,List.map_append,write,
    show 2*(i+j)+e.bit.toNat=2*i+e.bit.toNat+2*j by omega]
  exact p

theorem last (g : ready 0 x [e] u) (z : e.date=0) :
    Released (write x e) e.code (turns ⟨4,u⟩ 29) := by
  change Mix x [putEvent 0 e] u at g
  cases g with
  | @push i j _ _ v m =>
    rw [m.nil,←List.append_assoc]
    have h := ((store i .east).join (active 0 e z)).join (store j .west)
    rw [if_pos rfl] at h
    have a := Race.Merge.complete h
    rw [a]
    refine ⟨2*i,e.bit.toNat+2*j,by rw [write];omega,?_⟩
    simp only [ticks_add,scale,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
