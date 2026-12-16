import Rule30.PentaParityTable

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

theorem bank_out (w : Word) (h : t%4=0) : out t (bank w)=zeros (2*count w) := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    rw [bank,out,out,out,out,count,show (t+1)%4=1 by omega,
      ih (t:=t+1+1+1+1) (by omega)]
    cases b
    · simp
    simp only [Bool.toNat_true,show 2*(1+count w)=2*count w+1+1 by omega]
    unfold zeros
    rfl

def marker : Word := [false,false,true,false]
def input (w : Word) := bank w ++ (marker ++ bank (neg w))
def start (n : Nat) := 8*n+4
def visit (n : Nat) := 10*n+5
def pile (w : Word) := zeros (2*count w) ++ (true::zeros (2*count (neg w)))

theorem width (w : Word) : (input w).length=start w.length := by
  simp [input,marker,neg,start];omega

theorem size (w : Word) : (pile w).length=2*w.length+1 := by
  have e := complementary w
  rw [pile,List.length_append,List.length_cons,zeros_len,zeros_len]
  omega

theorem mark (h : t%4=0) : out t marker=[true] := by
  rw [marker,out,out,out,out,out,show (t+1+1)%4=2 by omega]
  rfl

theorem first (w : Word) :
    line source (input w) (start w.length)=pile w := by
  have e := flush (w:=input w) (v:=input w) (t:=0) rfl
  rw [Nat.zero_add,width] at e
  rw [e,input,out_append,out_append,bank_out _ (by decide),bank_len,
    mark (by omega),bank_out _ (by change (0+4*w.length+4)%4=0;omega)]
  rfl

def odd (w : Word) := decide (count w%2=1)

theorem letter (w : Word) :
    rule ((start w.length+2*count w)%4)=[odd w] := by
  by_cases h : count w%2=1
  · rw [odd,decide_eq_true h,show (start w.length+2*count w)%4=2 by unfold start;omega]
    rfl
  rw [odd,decide_eq_false h,show (start w.length+2*count w)%4=0 by unfold start;omega]
  rfl

theorem single (w : Word) :
    line source (input w) (visit w.length)=[odd w] := by
  have e := flush (first w)
  rw [size,show start w.length+(2*w.length+1)=visit w.length by unfold start visit;omega] at e
  rw [e,pile,out_append,zeros_out,zeros_len,out,zeros_out,letter]
  rfl

end Rule30.Penta.Parity
