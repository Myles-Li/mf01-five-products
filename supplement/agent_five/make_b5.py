"""Specialize D6=Theta(10W_1^2+W_2), generating an input and solver."""
from pathlib import Path
here=Path(__file__).resolve().parent
def convert(s):return s.replace('Q5','B5').replace('q5','b5')
def make():
 s=convert((here/'quartic5.py').read_text())
 s=s.replace('D6=0 chart','B=0 chart')
 s=s.replace(' ee=e-D6/8',' ee=e-(D6-(10*W[1]**2+W[2])*F[9].derivative(6))/8')
 s=s.replace(']+[P23]]',']+[D7*P23-D6*P24]]')
 s=s.replace('21,25,23)','21,25,29)')
 (here/'b5chart.py').write_text(s)
 t=convert((here/'make_q5.py').read_text()).replace('D6=0','B=0')
 exec(t,{'__file__':__file__})
 # There is no fifth-weight parameter in this slice. Never shift by it.
 p=here/'b5edge.cpp'
 p.write_text(p.read_text().replace('int b=d-cost(g);','if(g==1)continue; int b=d-cost(g);'))
 s=(here/'b5back.cpp').read_text().replace('SHIFT176 47','SHIFT176 39').replace('>=46','>=38').replace('<46','<38')
 (here/'b5back.cpp').write_text(s)
if __name__=="__main__":make()

